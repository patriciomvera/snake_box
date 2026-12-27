import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s29998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1319065) (lf 8043618185729653817398) (lf 1319065) (lf 1319065)) (node (lf 5167980549) (lf 5682227753418909384712) (lf 5167980549) (lf 5167980549)) (node (lf 16711999657) (lf 1108016361223667822) (lf 16711999657) (lf 16711999657))) (node (node (lf 6198790635083801870468) (lf 8043483056850111528976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 725164211529007112) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 9076437672385918910476) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641074869) (lf 9224480033421971603530) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907356971112272592904) (lf 6420178592157042720796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702859460773) (lf 115459526115350) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101266) (lf 9224119712466432475150) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153060609204125884)) (node (node (lf 12416393353) (lf 9150404802561591132190) (lf 12416393353) (lf 12416393353)) (node (lf 4094124085) (lf 891810593559330866) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 1107975678622351386) (lf 14832804045) (lf 14832804045)) (lf 3375389))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 1324087980348203014) (lf 8043744286519220420662) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 127008023109831) (lf 8781289765007005958152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925323) (lf 111061815083046) (lf 1925323) (lf 1925323))) (node (node (lf 15944059559941) (lf 7895990169053459496976) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452239) (lf 747686058225090572) (lf 16040452239) (lf 16040452239)) (node (lf 7583965257) (lf 945846091097194508) (lf 7583965257) (lf 7583965257)) (lf 136905775308983)) (node (node (lf 3422773267) (lf 6715398554930970476572) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322675) (lf 891801247240732698) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 1108019658282156046) (lf 14564368585) (lf 14564368585)) (lf 2105473)) (node (node (lf 85232590957989897477251090) (lf 8043699237328807100446) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 16980091053) (lf 1157536168196784198) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 111061009776666) (lf 14967070927) (lf 14967070927)) (lf 3195187))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 97318121824421) (lf 9298086856935755857978) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290619402) (lf 945846090828759048) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203773452495) (lf 9076689894855773044786) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828892453732493) (lf 9150512881256066826256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686383) (lf 1157509776159227918) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846519826) (lf 108861046964236) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1693423836756377656)) (node (node (lf 12147990661) (lf 9297996768450533867548) (lf 12147990661) (lf 12147990661)) (node (lf 12416639157) (lf 97867542044722) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 909818389160312854) (lf 138003542139091) (lf 138003542139091)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 9371765736944066543656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 1157555959674814538) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 1125991177314582566) (lf 1827033) (lf 1827033)) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 981891931754414110) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550791341) (lf 9371909873022863589454) (lf 12550791341) (lf 12550791341)) (node (lf 120960038027404) (lf 1098987169856929800) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 115462009143366) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 7527055291976643887128) (lf 96216999387271) (lf 96216999387271)) (node (lf 837769598330101906) (lf 134151224279054) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16443449557) (lf 134149948227598) (lf 16443449557) (lf 16443449557)) (lf 139105067163867)) (node (node (lf 30238247673863) (lf 7379481342685233922078) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685107379) (lf 1157533967026012198) (lf 12685107379) (lf 12685107379)) (node (lf 8191345281055680184474) (lf 15972810774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457297)) (node (node (lf 86441664369572614550798350) (lf 8043699246124900122670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 17248927854) (lf 2105535) (lf 2105535)) (node (lf 1892547) (lf 945866983428735050) (lf 1892547) (lf 1892547)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 99517145063557) (lf 9150485880549023481910) (lf 99517145063557) (lf 99517145063557)) (node (lf 696397) (lf 7453115184498247565320) (lf 696397) (lf 696397)) (node (lf 16174882985) (lf 1126035157779693686) (lf 16174882985) (lf 16174882985))) (node (node (lf 7379454317793767399558) (lf 6715326490739862650896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567662002190) (lf 909815644542287880) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532717199) (lf 891789696731103244) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513849524) (lf 135255903092846) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 79724190736521) (lf 7379409283991684235292) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 141303216979990) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1098987170259582990) (lf 8120901719) (lf 8120901719)) (lf 69826975227999)) (node (node (lf 17044376608787) (lf 7527109338470707314718) (lf 17044376608787) (lf 17044376608787)) (node (lf 8389107765) (lf 945853789087875122) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 7748380193164053757978) (lf 14832738461) (lf 14832738461)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 9371909859828724056118) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 90169080463368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856700463) (lf 115459861659686) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 42334217805837) (lf 9371729694952907980816) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 945844441829752844) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 1107975677682827276) (lf 14027448521) (lf 14027448521)) (lf 140204310323383)) (node (node (lf 1466515) (lf 6863008536317934354460) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925158) (lf 945844442769276954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 747682203089190934) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 120409073885339) (lf 9150512888952648220702) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 17248600134) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 16375824410) (lf 17114587351) (lf 17114587351)) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 11879653543) (lf 9298122885732774887482) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478226456770) (lf 1107975677414391816) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9372026984762366017742) (lf 1098989371698790450) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 25839664226315) (lf 6862891440528599253016) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879653521) (lf 801729253887852558) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 111060070252556) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712114361)) (node (node (lf 810733705035399300) (lf 9371873816738053865500) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622761) (lf 111061680865313) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 1107976775717404694) (lf 138003542139035) (lf 138003542139035)) (lf 3416479)) (node (node (lf 103914386186381) (lf 9371765739143089799212) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 1126010968322555978) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 11946721330) (lf 1810649) (lf 1810649)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 981891933633462330) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483674284) (lf 9371927887421373104206) (lf 12483674284) (lf 12483674284)) (node (lf 61028331806791) (lf 130851011411976) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846348531) (lf 137452242026566) (lf 16846348531) (lf 16846348531))) (node (node (lf 96217938911367) (lf 9371765728147973521432) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 1125988427059118094) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 747687707626749966) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034555501134010)) (node (node (lf 47830836371475) (lf 8043564129339985739806) (lf 47830836371475) (lf 47830836371475)) (node (lf 138001394393243) (lf 1157540564095877158) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 134156391399446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277079)) (node (node (lf 855771900802187406) (lf 9298086850338686091310) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105533) (lf 16778535034) (lf 2105533) (lf 2105533)) (node (lf 133056612319426) (lf 1107996570014367818) (lf 133056612319426) (lf 133056612319426)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 94569275629700) (lf 9371864823832450269238) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 1098955284019249160) (lf 1630279) (lf 1630279)) (node (lf 131956832010408) (lf 9224173768856100552742) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 5033271307) (lf 7895918111459421437968) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 1071945231127920648) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1125976880844029964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511223) (lf 9224480053213180903534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674566190327676371080) (lf 7895918118056491204636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 141303753916438) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 111060204470286) (lf 5973385241) (lf 5973385241)) (lf 140204578889967)) (node (node (lf 32437539397643) (lf 8855274911780210950174) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107381) (lf 1157555958064201778) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 9076545766473557393434) (lf 8523604059) (lf 8523604059)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3195259) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999046) (lf 9298239977124063477814) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270279) (lf 1107960283042856968) (lf 14564270279) (lf 14564270279)) (node (lf 1648386740299874350) (lf 135251071254566) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 95118293082253) (lf 9150404794865009737744) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 1071945231396356108) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 8781397853597086302220) (lf 16174948557) (lf 16174948557)) (lf 9372063017957968232630)) (node (node (lf 14161436819) (lf 9371765730346996776988) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161190) (lf 1071945232335880218) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 108862657576982) (lf 52232909840411) (lf 52232909840411)) (lf 2105585)) (node (node (lf 981871590655615122) (lf 8855401012569777553438) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341879) (lf 1107994370789785670) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1108019659087462426) (lf 17114587295) (lf 17114587295)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 878288799225069596) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 9298140900131284402234) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398212802) (lf 91268592222216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9372026984762097385646) (lf 135251876560946) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 43433863553039) (lf 6715326495137909162008) (lf 43433863553039) (lf 43433863553039)) (node (lf 11289668611578937106450) (lf 909815644944941070) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8929206034056095482002) (lf 16375709708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69827377979451)) (node (node (lf 954862087519223940) (lf 9298140883638609985564) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622825) (lf 1343649) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 13288128534) (lf 138003676356811) (lf 138003676356811)) (lf 3547567)) (node (node (lf 14832345229) (lf 7600878309163263246382) (lf 14832345229) (lf 14832345229)) (node (lf 516145) (lf 1157555960211685458) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 1125997774384349234) (lf 1777873) (lf 1777873)) (lf 3227975))) (node (node (node (lf 110510650499207) (lf 6715299469142098378768) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 9150666042126304673878) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 1126034056389017608) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 9224480031222948347974) (lf 16846315699) (lf 16846315699))) (node (node (lf 783713206245908614) (lf 7896125281440327368728) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460787) (lf 11007172630) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215151126) (lf 11007016974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372076526007534436538)) (node (node (lf 84023517438318590189256710) (lf 9371729702649489375262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325083) (lf 1157555957258895398) (lf 12819325083) (lf 12819325083)) (node (lf 8389369947) (lf 747687708432056346) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 999903581619609742) (lf 8855419035764380090414) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 1126030759531855982) (lf 1450145) (lf 1450145)) (node (lf 1892519) (lf 134154512793682) (lf 1892519) (lf 1892519)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 9150512902146787754038) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757849094) (lf 738668413341253640) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040943819) (lf 1098987171870195750) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 9297870661063897497616) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 88520081457164) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 747687707492532236) (lf 5436465225) (lf 5436465225)) (lf 1684415537855774774)) (node (node (lf 1204243) (lf 9297870667660967264284) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 747686059164614682) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 130851414065166) (lf 14564384981) (lf 14564384981)) (lf 9445881521099734106302)) (node (node (lf 50029859659787) (lf 7896107270340352737310) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058221) (lf 1157560356110778418) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1098976175948447770) (lf 8523604047) (lf 8523604047)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3342715) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 9372080996614564446262) (lf 31338833174537) (lf 31338833174537)) (node (lf 972891882211819656) (lf 747687707224096776) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735759) (lf 9224480013630762303526) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552966797) (lf 7896107262643771342864) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494582086001678942224) (lf 1157562552583929868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 7453286323483111211020) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 14295474323) (lf 7896044218846057807900) (lf 14295474323) (lf 14295474323)) (node (lf 8120639541) (lf 1157560354500165658) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 130852890460182) (lf 67626072694811) (lf 67626072694811)) (lf 3227907)) (node (node (lf 1286173) (lf 9298140884738121613342) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 945866983227408458) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 11141414950) (lf 1056857) (lf 1056857)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 878304192388087836) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749833) (lf 8043744299713359953998) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849485) (lf 7453286321284087955464) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657395039200477232) (lf 111063962566726) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 43433863667727) (lf 7895918115857467949080) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375436873746) (lf 10805690382) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14564368595) (lf 693632409685639182) (lf 14564368595) (lf 14564368595)) (lf 1702428837122097210)) (node (node (lf 47830433718291) (lf 7895963155152276619294) (lf 47830433718291) (lf 47830433718291)) (node (lf 67624059232283) (lf 135250937389174) (lf 67624059232283) (lf 67624059232283)) (node (lf 120410684874907) (lf 945866977925742614) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 34636696870935) (lf 9297996778346138517550) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 1157560358258262098) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 1071965573972082758) (lf 1712289) (lf 1712289)) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 5829873768000938803216) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 137449759055994) (lf 12684992677) (lf 12684992677)) (node (lf 131405666967755) (lf 7453124193896525578252) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576181) (lf 135253487173706) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927837191354310790) (lf 8855401009271242670104) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622757) (lf 108862456250390) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 1125990076326559758) (lf 135804116164807) (lf 135804116164807)) (lf 1711438235534327868)) (node (node (lf 31337759301641) (lf 7600878300367170224158) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845856947) (lf 1157560355305472038) (lf 16845856947) (lf 16845856947)) (node (lf 14832853205) (lf 945846092036718618) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 270361) (lf 8043618184630142189620) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 141304023384186) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1999012) (lf 16577781959) (lf 16577781959)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3244399) (lf 90117) (lf 90117)) (node (lf 1319057) (lf 9150422830154240180278) (lf 1319057) (lf 1319057)) (node (lf 696393) (lf 738667313829609480) (lf 696393) (lf 696393)) (node (lf 15503794345) (lf 1126030759733182574) (lf 15503794345) (lf 15503794345))) (node (node (lf 7379382255801213173892) (lf 6346391609265000529936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 747686057956655112) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 693631310174011404) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982863572) (lf 16376283218) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429036952849072140) (lf 6641539521041959993372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443154597) (lf 141301337702422) (lf 16443154597) (lf 16443154597)) (node (lf 1108004270019068102) (lf 7453286324582622838798) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089087)) (node (node (lf 14563877001) (lf 9297978755151535980574) (lf 14563877001) (lf 14563877001)) (node (lf 4094124061) (lf 1157533967831318578) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 1125990077131866138) (lf 16980353237) (lf 16980353237)) (lf 3490077))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 100617059377319) (lf 8855401025763917086774) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 1098956383530893320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 1098989370893484070) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 8043564121643404345360) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 801729253753634828) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 11007000588) (lf 5436416017) (lf 5436416017)) (lf 140204310421719)) (node (node (lf 5570256915) (lf 6862972507520915324956) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 1157533966220705818) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 1126034056791670798) (lf 14564368537) (lf 14564368537)) (lf 1056895)) (node (node (lf 85232590957988797898440714) (lf 7896134291938117009438) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 945864784204152902) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 115459056353306) (lf 17114587355) (lf 17114587355)) (lf 3227955))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335525) (lf 9371873833230728282170) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 11006967816) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452463) (lf 7748542335944778924082) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707908) (lf 9371873810140984098832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686313) (lf 90170759168014) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 1098987170125365260) (lf 120410953392339) (lf 120410953392339)) (lf 16712130805)) (node (node (lf 14295474309) (lf 9371783744745506291740) (lf 14295474309) (lf 14295474309)) (node (lf 12416639145) (lf 141299190890546) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 11140382742) (lf 121510733439131) (lf 121510733439131)) (lf 3318163)) (node (node (lf 10478164998020239958028) (lf 8043618178033072422952) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 134153975898186) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 891810593760657458) (lf 1827025) (lf 1827025)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 963877534855512118) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772016813) (lf 8855419053356566134862) (lf 15772016813) (lf 15772016813)) (node (lf 120960239378572) (lf 9224263824355973709832) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846332147) (lf 130855172161606) (lf 16846332147) (lf 16846332147))) (node (node (lf 113809185431687) (lf 7527091320773662916632) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089971177462849682) (lf 141303619895310) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16443482325) (lf 1107963581577740302) (lf 16443482325) (lf 16443482325)) (lf 140204578660539)) (node (node (lf 47830433718279) (lf 7527055295275178770462) (lf 47830433718279) (lf 47830433718279)) (node (lf 103916399648923) (lf 909818394999078950) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1998870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490065)) (node (node (lf 86441664369572614550765582) (lf 7896134300734210031662) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 1999009) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 13557334090) (lf 1990891) (lf 1990891)) (lf 3162451)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 9371846809433940754486) (lf 99517413499013) (lf 99517413499013)) (node (lf 630789) (lf 7748263089678137262088) (lf 630789) (lf 630789)) (node (lf 16711753897) (lf 7453286337776762372134) (lf 16711753897) (lf 16711753897))) (node (node (lf 7379454317793767399556) (lf 6862900443329807499280) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702695) (lf 945844441561317384) (lf 11879702695) (lf 11879702695)) (node (lf 122609439662223) (lf 9395421196) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135043461982617780) (lf 137454926381166) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316511015053) (lf 7526983236581629083676) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796951) (lf 16374833174) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401625) (lf 9076689875064563744782) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186634616894)) (node (node (lf 17044376608779) (lf 7600896314765679738910) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094009373) (lf 1157540564901183538) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 91269800181786) (lf 16980353181) (lf 16980353181)) (lf 3211559))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 819750800968704134) (lf 9150566945342316298294) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 747672307484508168) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 9224317884044176670758) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81000834017446539126980612) (lf 7527091316375616405520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 1157540562351046668) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1125990076192342028) (lf 16174948559) (lf 16174948559)) (lf 140204310192311)) (node (node (lf 1728659) (lf 7896026204447548293148) (lf 1728659) (lf 1728659)) (node (lf 1107989974287311026) (lf 1157540563290570778) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794139) (lf 10334978070) (lf 1794139) (lf 1794139)) (lf 2105599)) (node (node (lf 102815008776339) (lf 9371873817837565493278) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 1157555959406379078) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 135250265948186) (lf 14967038111) (lf 14967038111)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 9371909862027747311674) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982156300482) (lf 1125990075923906568) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9372026984762366017710) (lf 115460666966066) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43431850270731) (lf 7526974227183351070744) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 1157522970298957838) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 9076707888363561631756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445854497302812229816)) (node (node (lf 954848893111255172) (lf 8043744272225569259548) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622745) (lf 111061681578058) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 1125991174495322134) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 121506572230797) (lf 8043618180232095678508) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 1157562556744679498) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 1071954578855804978) (lf 1810641) (lf 1810641)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 963883583041880142) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15704899756) (lf 9372062995410194464846) (lf 15704899756) (lf 15704899756)) (node (lf 44535523106831) (lf 16375676936) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 9076870049835984470086) (lf 16577880275) (lf 16577880275))) (node (node (lf 113810124955783) (lf 8043618169236979400728) (lf 113810124955783) (lf 113810124955783)) (node (lf 169328817668149) (lf 1157562552718147598) (lf 169328817668149) (lf 169328817668149)) (node (lf 47834326425623) (lf 801730903155294222) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501002938)) (node (node (lf 30238650327047) (lf 8855220868584682405918) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325107) (lf 11141390374) (lf 12819325107) (lf 12819325107)) (node (lf 1810525) (lf 1126030756914511894) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 999887088878043278) (lf 9371873826633658515502) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1515697) (lf 17249026170) (lf 1515697) (lf 1515697)) (node (lf 1958119) (lf 1126010968523882570) (lf 1958119) (lf 1958119)) (lf 3293523)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 98967322140804) (lf 7896134305132256542774) (lf 98967322140804) (lf 98967322140804)) (node (lf 12027664488512367419398) (lf 9076428662987640897544) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136354878521512) (lf 7453376409769309945894) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1812062219) (lf 8043492064049366286352) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 134151224229896) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 6125012663782550487052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440148023)) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 137449758998550) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 1098989369282871310) (lf 8120901705) (lf 8120901705)) (lf 140204578889919)) (node (node (lf 50031738724379) (lf 9150422816960100646942) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 134152365285426) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 9224119719063502241818) (lf 6376087583) (lf 6376087583)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 9372026953419035902006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 6125012661583527231496) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090831) (lf 137450094542886) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112711552868493) (lf 9371765723749927010320) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 134151224262668) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 1098969577939058700) (lf 14027432081) (lf 14027432081)) (lf 9150697582724241866934)) (node (node (lf 12147957907) (lf 7527109337371195686940) (lf 12147957907) (lf 12147957907)) (node (lf 3825655833) (lf 1157555956453589018) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195803) (lf 111061680865302) (lf 67626341195803) (lf 67626341195803)) (lf 3187075)) (node (node (lf 981886983952629915) (lf 9371909846634584522782) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 1157560357452955718) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 801732004143317030) (lf 778329) (lf 778329)) (lf 3359031))) (node (node (node (lf 891803995215036551) (lf 878294296783290396) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879653541) (lf 9371927876426256826426) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1098969577670623240) (lf 1679437) (lf 1679437)) (node (lf 9372022478413690945710) (lf 137450899849266) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 25840603750411) (lf 6862900447727854010392) (lf 25840603750411) (lf 25840603750411)) (node (lf 1378133375436881971) (lf 1157536164438687758) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 135249326424076) (lf 1744981) (lf 1744981)) (lf 68727731871803)) (node (node (lf 954862087519273092) (lf 9371927859933582409756) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622809) (lf 2105508) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1071965570347876374) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 7896026214343152943150) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 134154512769106) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 909835987386449990) (lf 2105561) (lf 2105561)) (lf 3260743))) (node (node (node (lf 110512261111943) (lf 7526956208386795044880) (lf 110512261111943) (lf 110512261111943)) (node (lf 164930771066892) (lf 88520216551438) (lf 164930771066892) (lf 164930771066892)) (node (lf 52232104501263) (lf 9224479997138087886856) (lf 52232104501263) (lf 52232104501263)) (node (lf 16309182643) (lf 115462277578826) (lf 16309182643) (lf 16309182643))) (node (node (lf 927828394321764486) (lf 8043699234030272217112) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170917) (lf 91270269943830) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748167) (lf 1071946880798015502) (lf 119311441748167) (lf 119311441748167)) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 8043591150937750011934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16845889723) (lf 134151559979046) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 801730903960600602) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 1318945) (lf 9371927869829187059758) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 1157562559160598638) (lf 2105521) (lf 2105521)) (node (lf 16577847527) (lf 1108000968060878930) (lf 16577847527) (lf 16577847527)) (lf 3318163)))) (node (node (node (node (lf 106662426886276) (lf 3277175) (lf 106662426886276) (lf 106662426886276)) (node (lf 10846928735012546469894) (lf 9298086854736732602422) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 118211393167559) (lf 6124958618387998687240) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958123) (lf 9076689888258703278118) (lf 1958123) (lf 1958123))) (node (node (lf 15944059559947) (lf 9371657637358869921808) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452263) (lf 725164211797442572) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 801730903021076492) (lf 7583965263) (lf 7583965263)) (lf 140204444672243)) (node (node (lf 1812127763) (lf 9371657643955939688476) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1157516374034399258) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 16375726094) (lf 14564384969) (lf 14564384969)) (lf 9445881521099733975230)) (node (node (lf 50031738740763) (lf 8043681222930297585694) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 1125997774183022642) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 9076599809669085937690) (lf 6375989279) (lf 6375989279)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 1333096278779019272) (lf 8043681238323460374586) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1663051) (lf 801730902752641032) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 7453376416366379712562) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774704907479523460) (lf 7600977371862391160848) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702701) (lf 88520215674894) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 97865930522636) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1693423836756623416)) (node (node (lf 14295670931) (lf 8043618171436002656284) (lf 14295670931) (lf 14295670931)) (node (lf 3825541145) (lf 1125988427864424474) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 16375906326) (lf 67626072629275) (lf 67626072629275)) (lf 3252619)) (node (node (lf 33537051025421) (lf 9371927861033094037534) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 1157540566511796298) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 1071947981786038310) (lf 729121) (lf 729121)) (lf 3375425))) (node (node (node (lf 22541129293829) (lf 981891931620196380) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879653513) (lf 8855401038958056620110) (lf 11879653513) (lf 11879653513)) (node (lf 120960239378634) (lf 97865662087176) (lf 120960239378634) (lf 120960239378634)) (node (lf 16175194321) (lf 1098989373040967750) (lf 16175194321) (lf 16175194321))) (node (node (lf 81604190059559036492267526) (lf 8043492068447412797464) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 102816619602099) (lf 17248141326) (lf 102816619602099) (lf 102816619602099)) (node (lf 134705007206611) (lf 90169483116558) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936633724986)) (node (node (lf 17044108140551) (lf 8043537107742221467678) (lf 17044108140551) (lf 17044108140551)) (node (lf 67624193450011) (lf 801732003941990438) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 13556596758) (lf 138003407855771) (lf 138003407855771)) (lf 3244303)) (node (node (lf 52228882915351) (lf 9371783754641110941742) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 1126015366369067090) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 134153707487302) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 6715317483540607893520) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 725156514947497992) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 7748272099076415275020) (lf 114912858300559) (lf 114912858300559)) (node (lf 134706483601589) (lf 137452510462026) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 9371909843336049639448) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 141300532297750) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (lf 139105067245757)) (node (node (lf 10330573028833030774806) (lf 7896026205547059920926) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001260109979) (lf 1125991174495322145) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 11007115290) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 270353) (lf 9371864822732938641460) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 1126035157578367094) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 16510124150) (lf 16577781927) (lf 16577781927)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 9297996782744185028662) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704851461) (lf 6124949611188743929864) (lf 5704851461) (lf 5704851461)) (node (lf 16712081609) (lf 135256306122870) (lf 16712081609) (lf 16712081609))) (node (node (lf 7379454313395251101828) (lf 6420178585559972954128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770711055) (lf 801729253485199368) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717255) (lf 90169348898828) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863540) (lf 137453047332946) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907429036952849072136) (lf 6715326497336932417564) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759972) (lf 1318934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621101254) (lf 97866064740366) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 69827243729007)) (node (node (lf 972878685320454280) (lf 9371765731446508404766) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 909824992068845618) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 6567788572444494970906) (lf 14832803997) (lf 14832803997)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 9150548930943806783542) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 9076437670186895654920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574799) (lf 9076707902657212792870) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42333143965709) (lf 8855220860888101011472) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 891801246301208588) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 1071946880663797772) (lf 7583965201) (lf 7583965201)) (lf 135805995245751)) (node (node (lf 5570453523) (lf 7600842270470639566876) (lf 5570453523) (lf 5570453523)) (node (lf 135802505322663) (lf 909815645750247450) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 9224480000436622770190) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 85232590957989897410068490) (lf 8043708244528061857822) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1157540566243360838) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 9224317877447106904090) (lf 14967070879) (lf 14967070879)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 8043735281518988918842) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 1071946880395362312) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143362735) (lf 111062620389426) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1171471) (lf 5829873772398985314328) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 747686058359308302) (lf 11879686289) (lf 11879686289)) (node (lf 133605361377491) (lf 9076689873965052117004) (lf 133605361377491) (lf 133605361377491)) (lf 16712130777)) (node (node (lf 14295670941) (lf 7527172387765978988572) (lf 14295670941) (lf 14295670941)) (node (lf 12416639129) (lf 108862658322502) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1071947978161569814) (lf 138003542139083) (lf 138003542139083)) (lf 3326211)) (node (node (lf 10537361549) (lf 7896134297435675148328) (lf 10537361549) (lf 10537361549)) (node (lf 17114325175) (lf 1107996569813041226) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 909824992270172210) (lf 2105567) (lf 2105567)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 981891933365026870) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115117) (lf 9150566958536455831630) (lf 15772115117) (lf 15772115117)) (node (lf 1695823) (lf 9224281838754483224584) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 16376184902) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 7896026202248525037592) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089973376486105234) (lf 1107974028549603342) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1098999269854716114) (lf 738675010813771790) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 138005018534075)) (node (node (lf 47832447000599) (lf 7600842271570151194654) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107355) (lf 1157536166049300518) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029609626) (lf 16509747222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522833)) (node (node (lf 105014032031887) (lf 8043708253324154880046) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 2105588) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 1071967772995338314) (lf 1925315) (lf 1925315)) (lf 3195219)))) (node (node (node (node (lf 1161938600137375748) (lf 3441009) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 810742502202318980) (lf 7896125297933001785398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 696325) (lf 76974940848136) (lf 696325) (lf 696325)) (node (lf 136355549855944) (lf 7748434242956652068902) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 11879702671) (lf 10805641224) (lf 11879702671) (lf 11879702671)) (node (lf 131405532684431) (lf 1071933684510277644) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 16510779510) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 7600770212876601507868) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680279) (lf 16375881750) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 9224263827654508593166) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186097745982)) (node (node (lf 32437673631771) (lf 7896044219945569435678) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 11946696754) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 8781397861293667696666) (lf 6376087639) (lf 6376087639)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531660455) (lf 9298140897932261146678) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4899528713) (lf 9126985736) (lf 4899528713) (lf 4899528713)) (node (lf 1648386740367253550) (lf 130853024677926) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 86321394720901) (lf 7600878292670588829712) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703087) (lf 10805673996) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 7305658327697637818380) (lf 14027448465) (lf 14027448465)) (lf 9372063017957968363734)) (node (node (lf 12013756563) (lf 8043600157037493141532) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277862) (lf 10805788698) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626206978075) (lf 91270471270422) (lf 67626206978075) (lf 67626206978075)) (lf 2105597)) (node (node (lf 120409073901723) (lf 8043735266125826129950) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 134153707462726) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 137449289236506) (lf 17114587343) (lf 17114587343)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 12416524455) (lf 8855419042361449857082) (lf 12416524455) (lf 12416524455)) (node (lf 1053955576194228418) (lf 6567788562548890320904) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8855513644349823500462) (lf 130853829984306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 25840603766799) (lf 7895909108658213191704) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 891801246435426318) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 115458116829196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056315)) (node (node (lf 954862087519273106) (lf 8855419025868775440412) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622837) (lf 111061681315914) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 11945787414) (lf 138003676356819) (lf 138003676356819)) (lf 3482023)) (node (node (lf 121508719730843) (lf 9371873825534146887724) (lf 121508719730843) (lf 121508719730843)) (node (lf 9371806279240076607646) (lf 14094180434) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105565) (lf 134152365310002) (lf 2105565) (lf 2105565)) (lf 3342661))) (node (node (node (lf 79791760605869319544422404) (lf 1135039060579942512) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15704998060) (lf 9298140915524447191126) (lf 15704998060) (lf 15704998060)) (node (lf 61028197556295) (lf 135249057988616) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1108019662040252486) (lf 16577880243) (lf 16577880243))) (node (node (lf 113811198697607) (lf 7527172385566955733016) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622771) (lf 88521021014038) (lf 12416622771) (lf 12416622771)) (node (lf 65426781003799) (lf 891802895702867982) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034554964132026)) (node (node (lf 47832447049751) (lf 9150368773764572102686) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 17248337958) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 135256305745942) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 999903581619609754) (lf 9150548926545760272430) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515681) (lf 141303620681838) (lf 1515681) (lf 1515681)) (node (lf 2023655) (lf 14094205010) (lf 2023655) (lf 2023655)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 8043708257722201391158) (lf 98967590576260) (lf 98967590576260)) (node (lf 1468216364308684806) (lf 9224002615577585745928) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 136355549610152) (lf 7748524314949199642662) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 5033287691) (lf 8855148803294062952464) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 1107974028146950152) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 84671790792716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826975031351)) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 141304022384662) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 9076707889463073259534) (lf 5973286937) (lf 5973286937)) (lf 140204578824383)) (node (node (lf 50029859659795) (lf 9297996769550045495326) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107357) (lf 141303620190258) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 7305712378589747757082) (lf 8523604055) (lf 8523604055)) (lf 3408169))) (node (node (node (lf 1543577607) (lf 3244411) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 9298276005921082507318) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 7748326140072920563720) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090799) (lf 1108019659892768806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 8043618164838932889616) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 1107974028415385612) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 9076545758776975998988) (lf 16174948553) (lf 16174948553)) (lf 9372063017957162926262)) (node (node (lf 14295441555) (lf 7600896313666168111132) (lf 14295441555) (lf 14295441555)) (node (lf 3825639465) (lf 134151224377370) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 115459727441942) (lf 67626072694859) (lf 67626072694859)) (lf 3195139)) (node (node (lf 981886983818403986) (lf 8855419026968287068190) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 1126008769299300422) (lf 8523341871) (lf 8523341871)) (node (lf 778321) (lf 891803996690890790) (lf 778321) (lf 778321)) (lf 3522871))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 8043708269816829296716) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996941) (lf 9076545756577952743432) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200722992) (lf 9224443991430813040690) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 43432789794827) (lf 7526983234382605828120) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378131176279400466) (lf 945844441963970574) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5973385299) (lf 137448349712396) (lf 5973385299) (lf 5973385299)) (lf 69827243499579)) (node (node (lf 17044108140563) (lf 6715371534432717832222) (lf 17044108140563) (lf 17044108140563)) (node (lf 1531963) (lf 141303217422446) (lf 1531963) (lf 1531963)) (node (lf 138003676356763) (lf 134153706717206) (lf 138003676356763) (lf 138003676356763)) (lf 3293449)) (node (node (lf 1302559) (lf 9150404811357684154414) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 141303620452434) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 945864784405479494) (lf 1777825) (lf 1777825)) (lf 3293511))) (node (node (node (lf 92918464454789) (lf 7895891089861657165840) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686309) (lf 111061479989322) (lf 11879686309) (lf 11879686309)) (node (lf 61028197523471) (lf 5682236762817187397644) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 130855440597066) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927837190414786694) (lf 7896134288639582126104) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702322573477) (lf 141298384551958) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 134151425605646) (lf 135804250415303) (lf 135804250415303)) (lf 14020102025499227422780)) (node (node (lf 84023517546408279781031942) (lf 6863008537417445982238) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 138001528610971) (lf 141303620091942) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 891802896508174362) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 270367) (lf 9372062977818008420398) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 141303754948726) (lf 2105505) (lf 2105505)) (node (lf 16040911047) (lf 1126015366570393682) (lf 16040911047) (lf 16040911047)) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3309943) (lf 1089541) (lf 1089541)) (node (lf 1324083581899038726) (lf 9371873831031705026614) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 113812943986823) (lf 7305550239107557474312) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 9224263840848648126502) (lf 16846250187) (lf 16846250187))) (node (node (lf 42332338626571) (lf 7895963147455695224848) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819226767) (lf 90170759151628) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 891802895568650252) (lf 5436465169) (lf 5436465169)) (lf 140204444672215)) (node (node (lf 3422740499) (lf 6862945485923151052828) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 801729254693158938) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 135249460641806) (lf 16711885015) (lf 16711885015)) (lf 9445881521099197104318)) (node (node (lf 50031738707979) (lf 7600977379558972555294) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 1157562555134066738) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 108861986488346) (lf 8523603999) (lf 8523603999)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 7896134307331279798330) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486230763086635018) (lf 891802895300214792) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 132507191861423) (lf 108863597101106) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 918820095555379332) (lf 7896134284241535614992) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702697) (lf 141296773808142) (lf 11879702697) (lf 11879702697)) (node (lf 1522263958689046546) (lf 1098976175008923660) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 13872528070710259286072)) (node (node (lf 12147990681) (lf 8855274910680699322396) (lf 12147990681) (lf 12147990681)) (node (lf 8120639529) (lf 1157562553523453978) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 135250937036822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260675)) (node (node (lf 51129237069837) (lf 7600842277067709333544) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 13557309514) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 134151560003622) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193))) (node (node (node (lf 40133315338245) (lf 878304192522305566) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416524425) (lf 9150548944137946316878) (lf 12416524425) (lf 12416524425)) (node (lf 114362968260748) (lf 9224173752363426136072) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194289) (lf 9076707920249398837318) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723237347941498886) (lf 7895963151853741735960) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816619585683) (lf 1071945231530573838) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832804051) (lf 747675606019391502) (lf 14832804051) (lf 14832804051)) (lf 140204713140459)) (node (node (lf 30238650343447) (lf 7527046288075924013086) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949019) (lf 1157522971909570598) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407790235) (lf 134153975185430) (lf 138003407790235) (lf 138003407790235)) (lf 3375377)) (node (node (lf 34636696870927) (lf 7600959373956556062766) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 1157562557281550418) (lf 1564849) (lf 1564849)) (node (lf 1925351) (lf 1107994370991112262) (lf 1925351) (lf 1925351)) (lf 3260747))) (node (node (node (lf 110512261177481) (lf 6862891436130552741904) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 725157614459142152) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967751) (lf 78074720927756) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028053) (lf 1108019662308687946) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 9372062965723380514840) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187381) (lf 111061479538710) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061571270) (lf 1098969578073276430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606975676)) (node (node (lf 84628054252200188107210760) (lf 8043600158137004769310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856923) (lf 1125991177113255974) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 1071946881603321882) (lf 16980353243) (lf 16980353243)) (lf 3293467)) (node (node (lf 1319071) (lf 7527109351664846848054) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 1157562559697469558) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 16778559610) (lf 15503777959) (lf 15503777959)) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3342703) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 7896107283534492270646) (lf 95119098552453) (lf 95119098552453)) (node (lf 598021) (lf 6567671468958578475016) (lf 598021) (lf 598021)) (node (lf 16712081577) (lf 137455329378426) (lf 16712081577) (lf 16712081577))) (node (node (lf 7379454317793297612932) (lf 6641539514444890226704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 891801246032773128) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 747674506507763724) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004367540) (lf 16376512622) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82209907429036952849055752) (lf 6862900449926877265948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 2105366) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 108861181181966) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69827243728959)) (node (node (lf 1269787) (lf 7379535385880762466334) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1157536166854606898) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 7453232287984164061210) (lf 16980353229) (lf 16980353229)) (lf 3490079))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 100617059360903) (lf 9298122883533751631926) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9224011622776840503304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574767) (lf 9224281855247157641254) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217707533) (lf 9150368766067990708240) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 909815644810723340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 134151425589260) (lf 14027448525) (lf 14027448525)) (lf 140204310323415)) (node (node (lf 1269907) (lf 8043564128240474112028) (lf 1269907) (lf 1269907)) (node (lf 855785096552530086) (lf 1157536165243994138) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564270233) (lf 90170288455702) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 120407194837147) (lf 8855364983772758523934) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 13288874054) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 130852219371546) (lf 14967038159) (lf 14967038159)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 8043744288718243676218) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 134151425556488) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773255855) (lf 8781560004074392862770) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 17043571204107) (lf 6715317487938654404632) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 1157516373229092878) (lf 16174686381) (lf 16174686381)) (node (lf 133605361344659) (lf 7748542315054057996300) (lf 133605361344659) (lf 133605361344659)) (lf 16712130745)) (node (node (lf 14295670917) (lf 8043708243428550230044) (lf 14295670917) (lf 14295670917)) (node (lf 16711622839) (lf 141300533067846) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 134151558971414) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 14832345243) (lf 9371909852132142661672) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 1157560357721391178) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 945853789289201714) (lf 1826977) (lf 1826977)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 1144021519950659638) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772115119) (lf 9298140911126400680014) (lf 15772115119) (lf 15772115119)) (node (lf 44535523139655) (lf 115457848393736) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 135253218738246) (lf 16443662515) (lf 16443662515))) (node (node (lf 113811198713999) (lf 8043600154838469885976) (lf 113811198713999) (lf 113811198713999)) (node (lf 1089973376620322962) (lf 1157560353694859278) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 84671925010446) (lf 1761367) (lf 1761367)) (lf 9372081034555501134042)) (node (node (lf 30238650327059) (lf 7895990176750040891422) (lf 30238650327059) (lf 30238650327059)) (node (lf 16845873339) (lf 945847192018108454) (lf 16845873339) (lf 16845873339)) (node (lf 9224362949183415074970) (lf 16778215446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211543)) (node (node (lf 122606218076303) (lf 9150512897748741242926) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 17248993398) (lf 1548449) (lf 1548449)) (node (lf 1990851) (lf 134153975922762) (lf 1990851) (lf 1990851)) (lf 3227987)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 98967590600869) (lf 8043699250522946633782) (lf 98967590600869) (lf 98967590600869)) (node (lf 1459212463857270788) (lf 8781280757807751200776) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 136355549855912) (lf 97867675353126) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1812045835) (lf 7600770206279531741200) (lf 1812045835) (lf 1812045835)) (node (lf 16040468655) (lf 17248092168) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491791) (lf 134149814009868) (lf 131406606491791) (lf 131406606491791)) (node (lf 69827109511255) (lf 16779214970) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316510998665) (lf 7822131141761518780444) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 135250735710230) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 7748542316153569624078) (lf 8120901717) (lf 8120901717)) (lf 115457138711701987074490430)) (node (node (lf 50029859676187) (lf 8043618172535514284062) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 17248436274) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 1098969578878582810) (lf 6376087631) (lf 6376087631)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 9150666024534118629430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 134149545574408) (lf 14027399367) (lf 14027399367)) (node (lf 1648379043718479918) (lf 16375922726) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 95117487743109) (lf 7896026197850478526480) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 17248124940) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 91268860657676) (lf 14027432137) (lf 14027432137)) (lf 9372063017957968363702)) (node (node (lf 14161240211) (lf 8855256896282189807644) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287311014) (lf 17248239642) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909905947) (lf 97867541135382) (lf 52232909905947) (lf 52232909905947)) (lf 2105593)) (node (node (lf 837756402579759250) (lf 8043744273325080887326) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228309023) (lf 141303620354118) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 1099009161297772570) (lf 14966972575) (lf 14966972575)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 1135014318145765392) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 9150566947541339553850) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173263995074) (lf 7305658325498614562824) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9372026984762365821102) (lf 16376021042) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 43432789811215) (lf 8043483061248158040088) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 1157533965415399438) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 130851279847436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 69827377979483)) (node (node (lf 954862087250788484) (lf 9150566931048665137180) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416524441) (lf 115459728089170) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 1125997771565187094) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 12684861581) (lf 9298140892434703007788) (lf 12684861581) (lf 12684861581)) (node (lf 516153) (lf 17248698450) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 1107983375874834482) (lf 1810593) (lf 1810593)) (lf 3211591))) (node (node (node (lf 92918464454791) (lf 5829855753602429288464) (lf 92918464454791) (lf 92918464454791)) (node (lf 15704998062) (lf 9371927891819419615318) (lf 15704998062) (lf 15704998062)) (node (lf 43435743043599) (lf 137448081276936) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1126034060549767238) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198828687) (lf 7896107267041817853976) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025331) (lf 141297579147286) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 909817294212382734) (lf 65426780905495) (lf 65426780905495)) (lf 9298289549712696230074)) (node (node (lf 84022336846697872777953286) (lf 9297942726354516951070) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138001528610995) (lf 1071947981584711718) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869901) (lf 1126035154961088534) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 8191210140627843104910) (lf 9371909855430677545006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 1157560360137310318) (lf 2105529) (lf 2105529)) (node (lf 1892551) (lf 1071972171041849426) (lf 1892551) (lf 1892551)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8855364996966898057270) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195910) (lf 639585915353808904) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846282987) (lf 108862791794726) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033385995) (lf 9150296708473952649232) (lf 5033385995) (lf 5033385995)) (node (lf 12819226791) (lf 725157614727577612) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125265038) (lf 1098962980869193740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1684412239320891446)) (node (node (lf 7674638256168252833928) (lf 9150296715071022415900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 90170759266330) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 115458251046926) (lf 8120901657) (lf 8120901657)) (lf 140204310257855)) (node (node (lf 32437673615371) (lf 9371783745845017919518) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091067) (lf 1107983375673507890) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 97866870046746) (lf 6376054815) (lf 6376054815)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3277179) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 9372062982216054931510) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 84671522357256) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735783) (lf 1126034058402283558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835717) (lf 7527172381168909221904) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 1125988426924900364) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 9224119711366920847372) (lf 14027399313) (lf 14027399313)) (lf 9372058511608756486326)) (node (node (lf 12147990675) (lf 7822257242551085383708) (lf 12147990675) (lf 12147990675)) (node (lf 3825639449) (lf 1107974029354909722) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 1343510) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 981886983952621714) (lf 9150566932148176764958) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341855) (lf 1157562556476244038) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 909818395200405542) (lf 761945) (lf 761945)) (lf 3506491))) (node (node (node (lf 13745036271623) (lf 878301993364799516) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524453) (lf 9371927886321861476428) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 9224119709167897591816) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132323012656) (lf 9224480020227832070194) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863536651) (lf 7600770210677578252312) (lf 43433863536651) (lf 43433863536651)) (node (lf 1378133375302656018) (lf 1157540562485264398) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 134704738771155) (lf 9076870017950147264524) (lf 134704738771155) (lf 134704738771155)) (lf 13946306041455445753914)) (node (node (lf 30238247673875) (lf 6862945487022662680606) (lf 30238247673875) (lf 30238247673875)) (node (lf 33539064487963) (lf 16375906465) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855819) (lf 1107994367903711254) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 17044242358287) (lf 8043618181331607306286) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 1108000967859552338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 13288898630) (lf 2105553) (lf 2105553)) (lf 3342663))) (node (node (node (lf 110510650499205) (lf 8043465042451602014224) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686285) (lf 141303216980001) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300615) (lf 738668413609689100) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576213) (lf 16376217674) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 8043744270026546003992) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154611) (lf 97867339808790) (lf 16443154611) (lf 16443154611)) (node (lf 122609976631495) (lf 1107975677817045006) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025499227422780)) (node (node (lf 1253401) (lf 7527091324072197799966) (lf 1253401) (lf 1253401)) (node (lf 12550824091) (lf 1107976778603741222) (lf 12550824091) (lf 12550824091)) (node (lf 8389369885) (lf 909817295017689114) (lf 8389369885) (lf 8389369885)) (lf 3195163)) (node (node (lf 270365) (lf 9371765743541136310324) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 137455329353850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040911015) (lf 15973253230) (lf 16040911015) (lf 16040911015)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3342711) (lf 872488965) (lf 872488965)) (node (lf 1324087979945549830) (lf 9371900852629469298742) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 118210990497927) (lf 78074452492296) (lf 118210990497927) (lf 118210990497927)) (node (lf 2056427) (lf 7748542329347709157414) (lf 2056427) (lf 2056427))) (node (node (lf 42333143932939) (lf 7527055287578597376016) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583343) (lf 141298251169804) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 909817294078165004) (lf 7583965261) (lf 7583965261)) (lf 140204444672183)) (node (node (lf 5570224147) (lf 8043555121041219354652) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 1157522971104264218) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384921) (lf 137448483930126) (lf 14564384921) (lf 14564384921)) (lf 9445881518900173848766)) (node (node (lf 85232590831888008332066826) (lf 7896125284738862252062) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 909835987185123398) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1098987171064889370) (lf 14967070935) (lf 14967070935)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805896) (lf 8043708259921224646714) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1486237360156401674) (lf 909817293809729544) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140203773485231) (lf 1098987172675502130) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891648401540) (lf 8043708236831480463376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 725164211931660302) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157712302098) (lf 7453376395475658784780) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 13872528070710259286072)) (node (node (lf 14295670937) (lf 9150422815860589019164) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 91270472278054) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 137449960325142) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 10478164998020239958042) (lf 7896026211044618059816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325179) (lf 17248632906) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 1107976778805067814) (lf 1827037) (lf 1827037)) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 963877533244899358) (lf 22541666164741) (lf 22541666164741)) (node (lf 6789194545579406164104) (lf 9298122896727891165262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 990906280989769868) (lf 108860778528776) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011731607728) (lf 9224281872839343685702) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 81605370723245044522893318) (lf 7527046284777389129752) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 133603213598867) (lf 1157555955648282638) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443416787) (lf 9529638926) (lf 16443416787) (lf 16443416787)) (lf 140204713140411)) (node (node (lf 47830836387863) (lf 6862972508620426952734) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 891803996489564198) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 14093533206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440913)) (node (node (lf 52231030431771) (lf 7600977388355065577518) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 15973228654) (lf 1564833) (lf 1564833)) (node (lf 1990887) (lf 1126008769500627014) (lf 1990887) (lf 1990887)) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 7379400270195359711248) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580074636) (lf 88519813021704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 1098956383799328780) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028021) (lf 1126034060818202698) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854093) (lf 6346391615862070296604) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058213) (lf 141300800765974) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 9076545759876487626766) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153060609606779068)) (node (node (lf 10330573028833030774792) (lf 8855256897381701435422) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9224227824150620029082) (lf 1157562554328760358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 134151425703962) (lf 14832853149) (lf 14832853149)) (lf 3326235)) (node (node (lf 1319069) (lf 7896044233139708969014) (lf 1319069) (lf 1319069)) (node (lf 630857) (lf 630578716099051528) (lf 630857) (lf 630857)) (node (lf 16175128777) (lf 134156391841902) (lf 16175128777) (lf 16175128777)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3427783150a0a0cbc4728221115e019474fc7931d3e105a7c9c30f163d3e46097801a9f1f14d425f4f8d86061a127c5c2c3040a097a7c4c3f908513e1e257843883df0f842e281ee9f0b19b419346bf8b7a1afc3fc4f838b7a1c2c42287f49f030ff427f47ad8f5a0baa7bfc5eb0c363c3a7bec1ff072a0ee41fb4f7b8cc617a27bcc58108b53dde3e784169eeb17142e383f68f7b1ef41eb4f73824e06ba7b8c25f0be208ca7b0cf6107ad3dbe1fc841d00353db609381489ed7092419746b18d62177c35a4f698cd21ab27b3c75110011afe35f874b10493d960ff85890172074a3fec74f0ffa16f27b1cddd09d637ca7b0c7bb108b211c422476790661d9a7afcdf50a6e37aa7aec83d0f593d6e17583d70f5a20f43de4f59897e3d5e0d287e70ef320643bc4f55852e09ba1b7c36f063e19c41734a9f953e2a741fb4f5384023cec2e983f69ea319a42f44f4f8cc63b7a7a6c5fd0bd13d2e1cc82c307ed07a60fe81e89e93161c3804f478be217a27a2c05100353d0e17c824304253d062918f3a9e7f0bcc0a44f3d8402149c0c24f3b840206123acc75910661f6279cc05300351d1e3a3821c96872d0c3c54f37965e1f9a79ac0df1e4a1f42799ce9d0fb13cc65ea84c09e5f17d42f44f2d8c4217a2795c61b0bd13c8630d8f209e53037c793c78d1e4b20643ad4f2387f618842284f218be617a278ec61f1e393c7e30c85e89e3b0de41374f1b8c2e17a278cc5eb0e221ada39dc75b0e761e3410e442387f2108a387c7230e1d3c5e39486571e2b0f5c40788110f811cfe0028003034a1dec39f87dd08813c4e3f38835903220d2788c27b01753c3e33685e89e1b1e3c3b4c8050ed13c2e2e685c5026204b42b14f098a723b82571c5d707ea0fcc059811285a31cb439582d10c2e2b8c783c6711e0b0de43744ef79dee1052781c7f30fa91d1e3c984c10e8e1fb2780c04701e53bce00687438e861d024f9c9f308293b563a387929da71e4c20c8e9f8e8e1f5a571c2d1042e2b8c33485f31da91dde08d81d7034a037c3bb8e9390661d6258fced304412b8e16886170e621cac7798b1f05a2185c398872d0e563a7c37686e706aa177c331866f0c963a4c14082a117ea0c4431487a10e6e1e2c110803d15c53bee02287310e5e1834307842b046a105410e8ef78faa1fcc3c84e9f88ca2c7c16887310e5e14ac77b8557091212147498efb008a3a7c5ec8f010e6e1f3c20a842b0bd61832780c72f0e5a1f9425f84d317ea198c3414e9f808a185c398872f0e5a1cac1888f010e6e1e8416c83550dd2177c325828104421e443a187d51d3e1052780c0450e621cbc3c587cf043e105411a842b0c293bee74982d10c2e1cc43978bb3159e0c4401e8efb0c521e8439b85eb0c1e1e2c11a821e9df71cb439583550dd2198c5d74ef785a2185c2e685c51df615825cac41517171f3c39b87d908812c7e16886170e5a1cac2e685c517322c7c5ca86630dce3bdc5c585611ddf0ff477c4b8b88ca14ac2ab8489090a3bbc5c54eff89823bf65ea84189def3bdc1684efb87fa19bc77cc5eb0bd13bde30b8ef58e621cac779c5eb0c913bbe5658b83007a3b8627484191d2e2f563e78b4390661f92597c8190fb50b46396872b0c3e0b4477286e68c530c4416c42d18c3e17342e28b2f0ac20fec16886290bd2198c3388b94905f19c42f446298c3e1cb439585df0dd20de431447e3905e1f8a314c2d1172a1cb42ef82d10e5e1a141818b4285a32cbc295861f0e5a1cac7498ee10bbe1ba41aa8eef1de22f5416883110bda2f62168c5df0e5a1cbc34282e90d060b3416887a10e6e1e2c3e785ed0c51285e3158627142d18a610b83ef07c20ca43144ef18bbe1cbc3968ef1098212fc26986830bda2fd427485ef175d3bc62ef872f0e5a1fac3a187a705b20b5c18882e90d0a17b45fa4eef8e5e1cb45e88bed0d061a1426982e91dd53bb618884e91db93bae16b8edb097d3ba63f987ea9dcf20143f446298e621cbc39585ef174a011410f8221046a185421584150c5218ac5194ee19dc23b963318be4945f1cc4397872b146e28bc3128a189dc7011410f4ee1965e17342e2856107f63b7e30f85e89d2704947494edd89820b6476dc7eb0fe61e9a76cc03d050e088276bcbef08da2eca76ac72f0e560fbc1f083270d5d2cbe30f872d0e5619bc3748379171e187c33785570e5a1cac374852b165d3b4e3c587370f420b62768c02f02a13b3e398872f0bae174c2f78ecd88721852765c02f00353b2601e8045159d3b1e1878b10965f2efc1aa83fd042e2cbc763845316a63b2422a8aae9d930fcc1f0802d04f602fc10a826b01860a9c070813700352cbe04b8b2e9d8f1cbc396843f0fb61cec3d18b2f02422f943428ec585d20b5a761c72f0e5a137c34147a5900a1e92760c43f1d7f00343ed8ebd90321ce275dc109008e03d275cc5ed17dd27d634a89f494d71a4c5354eb78e5e1cb417a86849d6b11043efc7f30fbd3ace04b84409d63013c00d4eaf88da3ab62208eab883227ce75287d8905f20bc3e449f18e621cac4f889f30c4a1102754c2f70d093a9e023801a9d4b20cc3e74ea394d2189c5314ea189fe1ab274fc42b0c193a76419878a9d3711b420c4e998e621cac14d864a9d2f048c2604e9382422caa168ce9305a13a5602282209d27049409084df1655) (ReplayFast.packedGroup 6 0x44a3aec9d513ea27b21e9c3a30dfd07060f08785108e1d743c0810307a607027d7c4af0af6176a7d5c7290cad1bde396834d0cfe1b2a0a9c38f0ded05360a9801102993e9e2fe85f5054d20ee2de883b03c53e66017821291fb07dc39288fc9f1b19941fe812b09be133a3b0c33f0a2e16f43b0817a9ea709fc1344f158cd21ba2766ce9f043d3b1e14c826e9d5300ac00d4a398cd628e274cc33d047d2c1e095801a95b7204c3b1c7ff0ec52a3e15b84a50205294e1fa85d707e6045c023811294731cbc39585ed0d5926ee33085ed0bd122ce398872f0bae171424a84930bd6107430646f98aee1be445948258cc220942698682932f049c765477383f20cfc28b877302f51e0e3ff878292a72e6476e8bd8928719842f4442987f217bc214491b932e254c4a1819b1235265e4dd8997031e294a51bc66514670fe42f785e8943f17f41534659867a3c5432c49bb832606344dd474f8bea192209ac13517c91be63c1874f10821be250ec0eb03dd070e1c7857703ee070a3ccc8110f311dbe413876e942300ac7cc4a0b8f7e0f5a3b9c7730e9e20ac36040718e5e1cc42eb83f507e60454038806f0c290896398872b07e60f8411282a70c3619224fdc5eb0c1d27de0fc817f020e27263b788270ebd270620f860c8f67211c3d949318ffe1dca47ec5770b7923a6026801a91670e3c0e148678256133241dc8170fe91d863b788270ff11d363a68760902f211c3c247898d321cce3d0849f9066205a09ac49f026a1e243994825824a1cbc396872b0cc21ab4357868509ce0c1c17484bd1db60b523b2c31300f91cce3b287330cc20ad2399c733101a0ad4397872b0bf21aba407c027003520361f783e1064d1cce26f81350e621cbc396872b0f121d9439986610bda1abc342860f060e0ba411a8b6d17522f3c5c78045043e04943e5c78f0f4a0b52399c765026a1e2415a414784b2084a09ac1350ba6175c21c87310e5e1cb430a860d0f92177c7c641358e621cbc1fc85ef0c1e04d4397872d0e661a14341813b828e04ec00d47338cc21ccc3b2c72f0e5a1d923a8c01b024e158a399c2b5048e2d4a15acb8f17ce0fbc1f082b4826b1f2c3a8872f0e56175c2e985c507ea0fbc1f08135101a10e420f86610cce013c028832f03e23cec03e8733101e23f434988fa901f1cac40789b302ba2c1a407c165160d1d463e58751101b1cbc3968685028a1a0a3e5c015001e1f2c0a4880d0e5e1cb434287518cce1d42406c3f307de0fa41f08f528f970c0c17b87510f9601443e487310e5e174c2eb8ecc8f971cc439783f307de097c7d5473397323b1c5bc41358e621cbc39681350c1a051439947c98e621cbc2eb85d307e60fbc12f84390be218323d6c37f04dd1e26398872f0be2093c30747658cce3aa21c6c38d16a51d465c783ef07c201245b68327160e0c3c03e474b853208ba3a4c07500ee185239bc7510ec91cce2ef86848cab186c74c4509860600bc10a438d97ca1cac1c6830313f51286398872f0be2091c307438d8e5e1cb439883ef07c20ba45f28eb70d0a2e3c2ef86610c1e2f9c12382b596da0ca4158c31100f904fe3a6880e82731d243d6407d97ca04e4395873114661cbc03e8a0b09421cb451c87210c1a177c342813f13920ac41c6865910161d2441d86f90aee0514498413f8e5e1cb4398807d0c1a177c34285f10c2a04e439583f307de0fa47c5820500aa09fc09f80990e561cc4519872f146e01f4505851309421c8419f86c1104a1d2c15a81f90ebe24c405888b3056e041a15ac72b0e5e28dc03e8a0b0a261cb451c87211f5d04e603e8be5026b1cc4397872d0d06177c306407d8e5604e4508807d0812287a03ec72b0272284403e80550bae174c1fa83f30872142409a8117155e22cc05282b5028624c209ac07d00aa174c2eb8439026a1426395807d00aa17141fa83f307de0fa41f0804f083e07c47a98b07145226140af88e8827301f402a87310e5e3eac5f285d70b9a127c09c8462893f1cbc396868b06062d4a09cc23508a601f402a842b0ba6134c7c38021081e1f243e587330e6e1e243a9849f026b1cac3978a370e5a28e44338721005604d400d813b027227dc49883391f5d127e03e842b0e5600c40278051083a01ac56d8b6d143a034410d41358e561cbc51b88670a12145c51488e9083e04d400d42b58e56219c55780a512623e9c00d407d8e561cbc51b8a8f0caa10cc3988a3300fa0ad4406874b0f2e127c28b88e900fe08fc4e04655867a0cfc4e0807f11d1127e54784330e561cc4519807d056a20343a588250e5e28dc39086c0856b1cac3988a330e42175c2e685c50cb2195424f849b094a188c5088a1d1166118c084849680fb0ad415b89c100fa22ca7dac4ef14513ece29d8bba9f630adc25286589f5f0e3c2bb86c10df2208c7d6c83d107504fe09f88e89f573b3c3074ec38cca3b0a7d4c6030bd11dd63a887748ca301e400d464f8ca217743274fa78b9a0fd41f4812703a53e961f483e105a20dfa7cac66f1f290dee338837b025a0b9a7d1c09508793e865db846d17e53ade3338eb69dbb049476e4f9f89821fa600687e9100a1cf27cec5f30c913e6e2fa8f889f33049c00d4f97828606c27cac72d0e561b9c2ad82d081c32ea45b6804507e60fbc1f483e1008e03845838a8f1ea6174c2e283ef07c2)) (q (ReplayFast.packedGroup 6 0x11b404b84410fb620643d18a6705b126fe2ab8b6909d2299c76e408b937e3f8c2f6808a9293189c3128ed291ef1cb43958a5f14c21b3c52c4803808a3bdc74a449b8e5a1cac5368a4314961b3c524445f957210621c6c819100504ee29b8a58811704a404540e1862a13b4510408b81160ddc7dd408b81160a842e985c5027613f439585cd0ac603845d58bb717662e9459187050a723f6453740e18b8a173409d8563011617842ee85d701c23c8c22780ed1fd6118a070c13b01160a845fc85c50b9a158c14085d309fa175c248849b1f7609841c680e11fd50e3639583f50bae17341f481d308be2f845df870508da27344a48aaf01520e3224dcbef178e2f6423685351fa62962045c5eb0116081e5d58bb71fc22eca045c13b0bba09bc1bb85eb0b8a17342b1826b0ba613f42f08bf909363c8c232808b0e9201140c28705040e177c39583ef07c2011c1978fd305c61a4c03e8f8b0432271a3a4c72b1dae2dc20c2cbd11e122cca045cf2307ea174c1f783e116722f6429c8ff3008e022c1978fd3162206144d78a2102ba23da24dc5d30b8a13f42ef83f50bae0fbc1f084911d461d24023832f03da3f4c171869301ee3e2c52980b109363b3c5b889f50eb93b3e10c8315138a27d458447498bc21cc439783f50bae0fcc00d8feb0e9203d2751c7310e562fbc5e38bd908da14d47514bf98b8a17342b185df0e5e1cb45bf8bfd17ba2cf402284e902463b3c791846508321f3c41987e5097a134c5fc4ecf9d9e3e845e54fc39d7e11027dccaf516d23f2458d4ecf96fe2ff45ee8b3d1796011429b8ee0827717842ef85cd0b8a04c47e184cd09a23b3c7dc83770aca177439885e10bbe1cbc2e983f307de0f8409d804701da0cbc22682e31f0e1854179825e827717842ef83ef07c20cbc09d4fb98bbe04c47dc4ecf82623b3c7f74ff38bc2081e00d8feb040d3b3e2ef81310bba09ac1f783e1008e0cbc1718f8b1d9d3fc638286da9fdf3fac2f0801b0bba09ac103c3f307d209fc10380291d9d3fb6105827e9fd7178400d83f307de0094016825f1d9d3fa605b8462827704ec1714bf98d062fe27f3c0970a7611027f1c5ed1fc53a8e75189e494db1cb43958a6d148d3f8e5758ae70bd62b7c7f0c705026926fe2f689be946308843a1c00d0e861e424dfcfe10e621cb42e985c507de0f8419485eb1fb626fc27e8fbf14ce3f4c03e8a27144628c438286250c4e2dfc769c0451da528c61f083ef065201f47ed85d30b8a13f47df8bfd16f22e645ec8045024a3f8c03e81250bba1cc439682810c4e09bc51883550d9e3bc27dfc3e107de0ca43968bf316e22fbc5c88bd1062213a403e8a270da21b3c76e4ed796d22c6c38284e90a7229ba4dfcfdb07c20fbc19485d70ba617144df82811dae04bc2828a671f9e01f424889e31fca1c147df8bca9fcb0f841f7832914ce01f43968bf316e22e445848659008a04745138fe38da22c7a4f1c3e107de0ca4533807d0e5a2ff45f78b7917322c445e38045023a11b44f186d114353b5e4df82811fb60f841f783291dae3f8c53385df0e5e1cb403e870516fe2e7459e8045044204843c588330f420b54174868517f13f8e53389d29fb70f841f7832917562edc5d98b6105622e0a7e1c5c50ba6141255cc7d1125f1c1440c88030c61064600e83e107de0ca4398807d13a61c145bf8b9d167a011411081211f861e443f987d50e8210640068625011e064455c80b5125d274e5fe8b7917322ce402289d29daf2fcc5b88bef17222ccc0228a258622274e090835d163d26fe1f083ef065217842ef85dd0bae174c2e283f307d209ac137837f025e14145338fcf09a212440d681a901ee03e4529804704f6097c24d89bf0cb22eaa4dfc5d70b8a124403e8731145e285c3478ed68cb32fbc2778b08893701f4398872f0e5a1c845138a1313a62894511897b125626fc24d83b5055a07d41c786589faf3f4c7ed8bb29fa73f5c7e94fe18bda3f824f1c7311fc51d76398872b0eba278a7f1cb1f142e01f27f0caeb0bd63f327efc281163d3f765098a5d8d222972538c7310e5e29c43488a229fb72e947ecc4ed15f53f5e27484ef16053f5627580431f8d3b5e4e88ed7178d3f4e5ec84eb16213f4636d8f1309813f3e2f085df0ab213427e6c3e107de0ca456f8ac715ce2b2c158c70505613f2e5fe8bb70e62174c2e28505162a13bc1898a229f93010c78447498e92045a7e3c4191f8b00343e788330e693dde4198f769f872cf45fe8b9d02422bfe1888b1e93df2f1c5d0872b0ba6171457f850509de27ba7e0c7050c613efe7d08b9d14b72edc2e985c50a0a2c54277831314251a4e397872b0d251d9638287648ebb29843138a5a8d271d7434986910d1e274a349c72b0e5e1d7403e869313dd3ef623284409da73b4c1104a6d94da1b445374fbb8bbe3ee61f783e11f6f0cbc1734ebd89ce1062533cb6d17ce0c445c74a058e5a01f450086cf1409290e36a81349483287453486d114cd2876396872b147e290c3678a40914b189445280cf12d5273e4e586d1139d27d6315813491772ccc29d8bf2913f227c45d80d91119228e4f6889301b2228a4f6c0cf01a225a24d3c7310e5626ac4d3862712c9275608d81d70076037c0068ebd0eb5022e1fa8a1c8113022c00780888f0b07dc19d817e8cef19dc2f44781858a) (ReplayFast.packedGroup 6 0x1a54755428392f6033c45741898be217bc2f585c50bae022c062849707c20fcc15385e10bba0fd41f4826b04de0ddc0f78283031228b42268ae31eca0a142f688bb08ea2eca142c72f011603141f083f3054e0a1416985dd0bc217142eb8497145a11443a485df0e621cb439586030e82033c45488a50d1e2e8445047418e5e0a14398872d0e561c84442897112d625bc4b08901094a0adc2cc88a50a2623f432b813f0ff50a164b680cf114d062614183f5011603142ee85eb07c20fcc153826f06ee07bc1358aef0b8a175c24b82d3046a17842e683e912ca0a142f68603137a2de459c89dd0aca00f410e8093089a1e447b287f3124a1d040c4840700190a16141808b018a17ac1f083f3054e1ed2141c3f5011603142ee85eb07c20fcc153826f06ee07bc13585c50bae125c2f087310e5e1cb439583e9135228b458180d101b227d42268285050629dc5d58ae31eca11ac44c8879112a226c44b838f11761a4444482db1e2e0ce444349a9811617ac4d485ed13572de41438bee93530f841f7868d065e279a461c9ab019a230a460c9a9019a23024f3c08b018a17ac1f083f3054e177413585e10b8a175c24b8aef0b9a09bc1bb868d137a15942268ae307ea07bc2e985050d2a1cbc3958a6d14ba29824dec749026217842ef89818ba61714458c50509a11a56397872b0d2a29ac03e46958d1e1a5450c47b58b8a175c04580c5092e0fbc1f0868d065e269a169c5f105a51ce639c800c85a7022c06283f307c2296416946bb96663b4a19ec981019e22c2169c5ef05a63bdc75c82d30bba09bc3a4808b018a1784398872f0e5a1cac2eb85c5007a3e5419e8fa50bd6125c4e88a2d13d627a42f6861517662ff45e3842b0d9e02545ca433d8bba022c75c82d304de0314398872f0e561c841fa85d70b8a0b341bb81ef0bd6125c2f6861511762ecc59c842b08ea27ac4f389bd12ca200c1d8833d03ae0c5c3da87c7105a1aea75cc2d31d723bde2f68b789d730b4c0458287117717ac75c42d38bde0b4c346808b018a1cac2eb85c507de0f8445d85eb092e2dc458189eb134e1c141948aef16fd22ee169868d0bba09bc3a4808b018a17842eb85c507de0f8445d83291f4a17ac24b89a7145a27462ac845091771774169868d04de1cc439783ef07c20ddc2f5861508560cbc2e285d70116031424b87490bba3e5445d89a708ea3f845db49a7934e274245dc69309ce17142eb808b018a125c3a485dd1f2a00f42f085df0e5e1cb45d584170f9e20cc3ec88bb08a22e862618ba0934f1cbc39589eb0d22279a169c5dd04de1d244d382d31d862dd2767c08b0bbe1774396872b07d20f841bf8b1b0dce3b3c049852b08822d92169c68d07c20fbc194872f0e62185421585ef0bd60d543a4808b0bbe1774396803d1f2a0a1c7d28fdb17220c4477b84e7082e1f3c41987a105a60ba43428bec9def01f43a4812f0b8a175c04580c5092e1cbc7e78a2d14262cce3478a18934f17bc2e285d7011603142f584970bba09bc1fa837703de2ccc5b88b031636269c778c1d715e92cce04585dd04de0ddc2f785c50bd61a3413585d3050e141477848bb9666024c5168bc111761102778c08b018a1d240988aef0b8a175c24b85e10bbe17742e684d10aca11345aa85d70b9a3b5e13d84629d9f1d242ef85dd0e5a1cac2ab86e69037201440d4837900a20da3a4c5ef0e912fe62ae82d094d314e44d747498be21d22532cfdd14c1298e2e285cd0ac6174c27e87310e5e1cac1408b2714a628145328a6314d21a3c3138bee964f1d745fc8bf28e9317b404580c507c20fcc2f582a70b8a175c24b874907de0ca42e984fd0bba1cb4395826f06aa2c9c7ed8ea31f7e2d745298475050e1a4c4f589e917322f6436781251de12c9e2ee808b018a0f841f985eb054e09bc3a4837d164e3e945814ea3818a0f841f982a70b8a175c24b85d309fa3f6c7df84750eb9294e5db8a5317f92d765ae8b78964f1d2404585df0bba1cb439586e706fa14ac7d28b61164e2de23a4c5ed0e912c0e5b0847516e128b65818a2d17551d263a48bb3011603142ee85d70b9a17141f983e115de2ff42f58497054e09bc1bb85631e463a8a5fcc72d0e5617342e28a6114be23dc368856306ee28f25d0c68317d92d765b084e916d12c9e5b48b1b007e3b82581c47108ea2e82577c5df0bba1cb43958f0495730c545818f0915dd2abe5b0831515f529b645780cd12f51d2604580c507e60f843a48a598bd60a9a529c4e917b9292e5bf831516291d261f783e1065e1d22524c5c50bae031424b8bf317562f04524846f11ed29265d584e917a11d262e285cd1e3a177413783770ac6174c27e808b0d262924311828716c21d245bf4a498b8a173478e85dd04de0ddc2b1808b018a175c2f5849717e62dc45d58f23007a0614516c46f1781022e2f8808a944302bc13f408b8bde022a502ca051f662caa502c5390a6a2c9a070cbd117de2dc42e985c507de0f84197850101c22c224e6c12f0abd271e7e68aea937f2814521872d00fa28143688a2c8fb70f841f7832907d22fcc5b88bef17222f0418887db17a204bc1bf8b3306ba28123edc07d0e5e1cb429a8a2d14561b443478edc8117022c2f6872b0bbe177439686e906f20df41688b5d16362d84373852b06aa2de42f589bf16e22d740908b6116ca))) (q (q (ReplayFast.packedGroup 6 0x292456f40b58b8a07bc03c85d309fa02d47df89c71d4611d45ae82870eb502d603c81ef07c20fcc15385c50bae125c2e680b507f61144454826e816b01e40f783e107e60a9c2e285d7092e174c27e80b517e6294c4b5875c816b2264070407980ea0fd42eb83f302820fec03c8299009a2304763892504d608bc16e886b049e006c07880af022d01e62e985c509fa07bc39883ef07c201e47df8329016a2dfc5ce8bfd14a60c4403e8949144502d603c81ef0ba6171427e8fbf07c20fbc19485d30b8a13f43968a671fae01f451387050da21b3c4a9407982820fec2e280750e621cbc2e683ef07c202d422885631e160ddc136832f0c1a183c1708f8b008e01e43a840b58282174c2e284fd08ca061405a813514a62dfc0228bfd0e620fbc1f0832f14961e4c14240b587f60fbc1f08377025a09bc136832f016a0b8209ac18502820fec03a85e90cce04d43828bf4830b07bc03a8b7117e62fbc022818506ee09bc1408efa828307bc2eb85c50922050476389dd124a21ae1fa85c507c2279a0a0c5cd0b8a157c2eb81ef0922174c27e83ef07c20504158cfbf06520ac435dcb7f173a2ff418886ba85630f841f78329118621ac2368bc705622e1a435c5d30b8a13f47eb88f6828317342e2855f0bae07bc24885d309fa038444c8a53179604ec7d08377164e21ac0a048998b9a17142af85d703de12442e984fd1186126c4ff846d11320ddc4f749ff978e13a45dd49ef8bae07bc2e2849100ea298c77d40e18b9a17142af81ef17e62f445e0853501c1279e1bb81ec93bb0a6402680f885a701d4397872b0ba6171416949bd8c3e25c209dc5d70b8a12445e58fa10b8a17342b085d309fa2f2c5ee8a5302762cf24d4c5d703de171424880750ba60fbc1f08b7116f22d945bf846d0c3e180c194896f09fa0ff44b8c66f0bd125be34a872f0e562992263c3fd00ea131c2f4474987fa01d43a4496d807e3ab24b5ca2d08da2b4a4b2c72d0e56297c51e86d114c1131626285e892c30fec2e985c509fa07bc2eb8355124a125c228852b12c21c145cc8bd915ce049401f84751dfd25863958a6108ea2b2c56b81251fa1249603a83ef07c20cac46048fd8bae07bc2e2849111ee28b44fa846d15a62f1c14c870513dd230e2e685c50d9a157c2e984fd16ba2d9423688f68e7b1cf400648c18532013411948bb8ba6171427e81ef0bae12447eb849b8b9a1714366855f0e5623dc24d846d06ee2f1c502870514dd22a61bb8562914f01f45fe8b151f9613bc4a446bb80fa2fcc398872f0bae17142488bcb142e3e8435d48a58e5a1cac78a489b86aa3b7244cca1d14861cb43958a40912f2e441888bee8fd70fbc1f08377025a3eda05ac3f307d203b4077801b035e02d47f64141825a0fbc1f081b7036a03a400d832f02820b823c9c07d0c4e288a32ac0fd01b907be03a865516da186c39580750e621924232864b05020a842eb85c5092607bc3ad83fb13762eba3c5cea50f411ad603a872f0e56174c2e283ef07c20c9c27f86b483df01d432a8b6d03de175c39580750e62186c32485c50c960a84249828108ca19541f783e11d921e4c19488950eb62ecc5db8b83062208843c8878b0fe620cc3f587a1112e15647c68bae912f0c4403e872f0e5a2e94092862914861b44260868f14692256396872b06fa2fe4376479380ea1cac398861b0c960a842eb86490b8a124c1fd828108ca17a477d8667175d07be2eb872b00ea1cc430d86490b8a192c150849307f60a04232865503de26ec5ba8baf0eb701d477d41ef80ea1cac398861b0c960a84324828108ca195439781ef158e2d8458d803f0126183421584150fa220643ad8ef101bd07be0f780750e561cc430d864b05420a0432484651d923bec1688792910f14e425f48858a7213023dac3fb00ea17a23c9cbb3176e2e0c5128b2281170f841f7832914ce01f47d282d10e5e1cb44e9808b0d1e13bc51a86d1162907be2eb872b00ea1cc430d86490b8a192c150849307f607bc3a4c6730bd11d0679482208d2313bc20c41ef80ea1cbc39585d30b8a07bc169c66d1d4107be39580750e62186c324864b0542180c1fa81ef0502119432a86910ba6171427e85cd0ac63f5c1698bd917fa2c4459c81d714d11a465678ac715822b5c5758ae7008a3c22301c72d0e563c1a169cfd707de0f8419785d30b8a13fc169803f050a3ee45bf42d396462bec55781d712f50a167698ab91495062629c8e9680eb17bc2f8807481170f841f783290e5e174c2e28a670a0a01f44ff868f140501d60c48749011603142f085dd0bae17141f983e10bd6125c153826f00ea28b458189d11f4901d62ee808b018a0f841f985eb054e09bc2e285d7092e06243a485e107ea17b4142812f13a20df47ed803f05a607c403a42d38bda022c06283e107e60a9c16982350e5a1cac4d58b79178e2ff44f589e9043a0254367879308821ee43f04075811600fc1f0818907de17b419480c507e60a9c16982350e621cbc39583f50bae269c34a84190faa1fcc3c8807504b20454301407587c206241f785ed0652022c06283f3054e269c16982350e621cbc395825f00ea180e46188c10d22285c10f8b7080eb0b4c04580c50bc201c403a801a850b0f840c483ef0bda0ca42ee808b018a0fcc2f582a704de17142eb84971f4a2d845bc803f1d9e) (ReplayFast.packedGroup 6 0x1c9c36041bf83ee06fa385c7230e151c36391870c820307ec08046bd8e4e1af2083c1fb020d040e0fd810282ff07e40bf417b83f205ea0bec1f902f91bd639286f48ef71ffc3c3400d8f7200323b6c7b90f511dae3dc877e8ecb1ee43b6475d8fe61df23adc7f30ed51d563f987548eaf20443cd4753904e1fba3a8c83d0fe11d26402877a8e8b20643ab42b990660ae239ac8330ea516f640085bc8e431fec2de471f8ff216f238ec7f70b791c6e3fa85bc87af1f0c1eb47198f820f5a15cc79f057100363a2800c8e0f1cd400641e183ea0782082c1fb0209078e0fa81e287a71cb41e9470184061e0237fc1fb151d1bf63948fb08d970ff443346bb86923e2a35ac02d1e211a563968f488cbf00bc7a141178406045a088c2030221045610181148227080c08941d383fe074a226c3fb089907c60fe81f083db07f40f646598e62197a266c3fd0999132e1fe84ca89930ff4264442787f2109a212c3f90849133e1fe84ce89a30ff4268444987f61122228c3fb08a1112e1fd844a889f0fec22746578e5a1c02328c72b0e3d174e39786ca83d707f40f544c78e561c72262c72b0e35126e395871888cf1cb437f43f58e5a1bf21f4c39f1ec908f611e83d70f7e0b76413879685630f5c2de8f670f890ab63dd83d6850b0f5c3e387c483df17d42468191809e3e220c2c109017d03b608480f0801313a429a80ed000e00240a0c4411e6e1302076c4e90a6a03b40058efe81db13a429a8eac816b0494776407980f22ea2045c09313a901e60c2872f011601d439580790cd61abc1838a3909ce1cc4306860f085608d40708b6c811701e41fe8075137a061403c83fd03de01d40458fdb0ce617a4310849a811701e41fe81ef0bae17141f983e907c2050431080b50116125c15389d10f59022e0a0862100f20ff403a808b08a2131403c8141016a0a1404583fd0c4227441f483e106fe09bc1408a6707c20fbc194807d145e274c347896f0c4a29c2045c28507c202d40a0862100f20ff41f482ad0ab20dfc137826d050203b4263801b14ce06444e984ef01162bd2156c14100f20ff4310844f016a01d4398872f0ba60fa41f082ad06fe04bc306860f1f0e011c32842ad850a02d41f083ef0652299c4df8b9d114e2dfa142c1ef16e2011405a846700ea1cc4397860d0c1e10ac11a86591d9902d60a086210169081e4b789f50d25050603c81ef00ea1cc4397872d0bae17141f983ef07c2124415885e30c1a183c215823507ea0ca40a0852b040e0a9c4e3803f145a195c20a87d50fe61e44142896f134e130c143868316e90a165bc89ab0439081e2e283f50bae07bc24885d3055905061f083ef07ea0ca415885d703de171424880790ba60fa416e8141025e081c28289e306fe0a121fac2b10bc601e42e685c507de0f8409883f50562171403c83fd0bc6174c09888b0893701e409885e30b9a17141f783e105ba0fd62b283771f6d0b762f1807907fa2602158c5d703de1714248807907fa01d41f983e105620a9c05a89c7145a0b741fa84c503de175c2e2849107c20fbc15880b50652271c516849a8caf00fc5f78bc10d2a025475643f5807e0f841f783290e5a1cac1fa84670936139c20c87cf10661f6432b8bc7135602544f589f10d9e27a232bc3fd00ea269c1438b750c0719942f4449b80ea25bc5bc89ab1df5119e44b8b7087eb1cb403e8a1b0d9e285216ec3e107de0ca435d42b18bae07bc2e284910ba602d4156c50505622f045f78bf307c20fbc1948b71112e01f438380c50e4225bc7f2865908ce29c4156865705122024169c8470f390ac61f083ef0652278c533896f00fa11b43828bca850b25bc2368bcb16ca0c444df420787c20fbc1948b9d17321c14533807c828307bc2e280790ba61f6c28283fd09a219945f640b58e9201e6396872b0b9a171403c861f016a19a445286e706fa1ed42b040b5830a02d209dc2230c1d02d62e985c509fa01e430f860303de175c1f783e1065202d45d58b8317662d8418882d100fa2254248896f145e18943478a70816b02d403c861f0c060f841f783290ba6171427e81ef0e623f5c533807d144604ec2958bf90aba2dc45bc8b6915ea2c6c02186251dc104ee30f872d0e561bb4373837d0cc60b445ba40b580f2187c30186cd00ea1cc439789a9008a1834307842b046a3f5c5338ecc80f301e405a84a1168d02d605a807903de081a070c0451d9901e62e2807900ea1cbc2f1872b0ba63a8403a872f0e62183c07084a1028103862e985c509fa173403c86210abe175c0f7849107de0f8415885d30b8a13f403c86210bae07bc24885e30fd6038409d849b118627fc23689ee80f301e40c2c4a100ea1cc4397860f0283093c3e44135824a12f203cc079016b0b4c35a407983de175c2e283ef07c201e424b80b5028204d4195818517e62e745fe8aeb08ea296a0c2c1ef094217142eb849716aa174c27e83ef07c20cac7eb896112ca11d45658ae70eca2af209ac5c50bae07bc24b85d309fa0fbc1f0813512d606145fe832b12dd06160f781350b9a17142af85d309fa3f5c47e4141816a12842e285d703de01e424b83f50b9a0fcc1f483e102820fec22684510ac63c2c1bb826d04fe02e40f881ae828317140f783f50b9a0f842af8135117604ec1bb812d03e206da09ac5cd0b8a157c2e984fd17de)) (q (ReplayFast.packedGroup 6 0x1b441d68a58916316a41e286ab0989226e1d084668feb14a428f86b08efb18d432c45ff8cb2119c2ff86170e633dec32b46798cf20e742f4861708cd1cbe13583bb04d919262bd8581099d176e06180bd058a04522ebc03b1d261d9c06f87c102e91736126831d046101c60388a2e8b8b01c43fa43f780e222c21b4c07106d10fce0388fae87c301c43be42df80e23df203cc0710bb501d61fb807180f201d403883fb1dca3b7a168c03f08290ad6295846508a101e644d85e300e201d4398872f0b9a17141f983e100f2192416882b50ce6175c153826b04de2abc16f85631e4626fc22745d791360ad4339807100f2178c1fd85cd0b8a121c0278f23089a3c2c2b1801b06ee175c13642b585a22fac03c864911362f844ac8be70e0a0ad24dfc5d71ede18324b7c287163d25663308be4919b2cf44dc48b3831e25022ebc5d70b9a3fa244dc07107f601d4796484993b2276c36789d6904b21247d5464980e21864324480d846a084a396c48708a11cae2ce83b71f051a4e488815d11991a3e482815f118d12863348ede883f04bc2ad81b0883b042404143ef8c3e0df413641bf90821e0c0df42d189422d4a038cb5307de2fac03c83f900e212845b6899705a10fbe3668bbf0e5e17342e2841d0abe2f3c29a8b5309422f9475b8b8f101a0fbc5f38a67056a28ac4df868f113510767618be487df01d4397872d104908967de8f8880fb14ec5c5407180f201d4398872f00a201c44e08b4680e301d4398872f138201d4398872f0c1e01c40288b7907de0f84197804f158e2efc398872b116625bc11284710c9e2dc2038cbbf00ea1cc439782170c1e183403c804f083a107c0388225168e01f45f3420788e2277a03ec3ef07c2085c5a3832f0e621cac32785c503e225bc349820716122b7c18a807d14d92276277831501c10cf64ac89c5019e227203ec07d0e5e11c419e868f17de186c77a4b5d9d4a104a5aac61f15712d1e03a872f0e560fbc1f086b11f0a1ab259eca51031a254259cc12d036d06160128184966701441184b2b805607140938150964f1c147e84b238092006a3bbc09300761dda58dc559089d25d64c6897502ca234a58ac463089d27ce237803f13e63e8a588c051084d1efe04b87be960709ec016821095f719a42804aeb80522baa57ac3f91dbd2bbe1888ed295d709141084ae7824a3baa50ac23514292b8e0eb80de8c9301d4398872b090a192256bc32b04612b4e3d382d8959f0a1c01e821c901f012c4074acb82621342105c01104160b92560cfad0e3902b60d780ad01e12af609482e495730df413740ab811a02aa3d4c08d0f512abe1bb826e909304fc4244aab848a2aa6024822e951f191c32843d583f61c8438f874d0ede04141ea817e94ef074c1cd814e94e315e42b24a6f8ce204a417982e485830b0432c4a6b80a208ca534c5210a32108a532c66f0ab604bc2674a639f8a1052530c2bf022d297e35c86968f8b0a043e2443d88da10f252ec24713d208c4109834107820caa502c0411409296e2d684909433049450c4a598dea3eb43de48a5860e22924d5c259086626ac1088425058e225a529c55b1f19292e30b8ef89493156c09788a894870c4c520c11d05b128f61fe8f90833f1cf43a4819e947307b407c49f189de27c251ac303042528be1cc82bb07ed28b60178210944b17d421248fd8de21ba42be88fc943b2aac55483f694372cac59483f694330c4416a4a17858e196250ac2e9042528161098687046a1ae410f86971407206c3c749ff85ea084a4f4c5f113d127d6020821e905f047c2768315105d27c618a869893df13a440449eb89561092400c02d04b210cc40049e9848e08ba4f3cf610e19278e17a82e293ab095c4e9c2fb0425271e0938d8e935709642198610935304c417349a7804230e24c0c5ef084925ae012801a92cb3dc41154961804200d439c49538f4a1cf24a4c11b00191b9e37886e7072e195a492c2230c2923f61ce865691ef0d1c2e9447d88fa10bc212433182620b92196c33107b60cb2461c2810441137609584dd099d22ee29584e7115122c62a0854d0bb522a633784d08217042c05d48a7849a08ba452c2e905a922662588658912f12ac32c4895888221ae79b84be90cf00e420b48478be20a4c41ec249045d1eee29b87ba90671fa425e482f808205d2376c31500820882375c6ed0bc61baa413c315044120663b38174902307140d7477b8ef60f5a3dbc77b0f6d20260228416900b184430683510a3a174a400c10901091ffe122820c8ff700fc2378eab08791fe677987a705a91fde3f0843c8fe30d0c195436986d21fc23fac6630c2e1bc437787150df60fda3f9c4b302291fc61ba83f68fdf14a40a747eb85fe08523edc6170bee20ba3eac3c303e102ae07e80aa8f9f010c20b47c9804230a23e3c4e909da34c23e2c30704651f0e22087c189ce11947c447bf8a6e1094213846509ce1eee2208f370f091ee601a8ef28f6b0a9411747ad8742195a3d4c03301fa007c39c874501551e7e1fc85f51ef51e763fe884a8f3704b417247978f16105a3c9cf770e0d1e0601f87808f0f049c0e281b48f0b14dc74b478188de10620fbc13f0e4107060fb81c08ec307e43b046f983ee1be2348c0430d211dfe28887848ee71c9c3b941538e4a054a112c07504491df61a48f4a8d83) (ReplayFast.packedGroup 6 0x3da7c2caa1154a2ad42ea85c707da0f7c3828a99065e141418a8fb49efb3dc455c820303fa3d2c0468f7d1f1622847c3855916322c8459b85d50b8e0fb410181ff07be0cbc2828aed062a3e127c3cb2917462b7c5c48bd707da0f7c5b3832906223e1a7c5c20303fa013c24380f29f0f2f5c2ea85c7040607fc20884fd16023e162778f83915e026c4954f7d95aa156455f42838506284a56fc12d15bd3dc610181ff1ecb1ad45a84f4b87da0f9c1f883df143a156454d4b4b964210b45404ab99572080c0ff8b4b15a202347be4b4b9572024404a8a97040607fc35a8ac295fb00ac05e4ab987da080c0fe81ff07ce0fc41ef800b0a563e1c57e861b054209bc07880f704d60d540078015009a013c23280bd1572024404b8aa515322a8450e8a9b15be08a418782d90f423dc4752869115692ae610181fd01e20054137835517723e0c55c8adf1ec92bf67c385c7040607f40ff85d90016001c5a5849101ee03cc4ee8281001e005405e8f4b16c62a9c57e808f1f0a2c927a5c1fd03fe024404b8a9b035e2b7c7b04b4b9f0e0fb410181fd03fe0f9c1f883df0016001c02780f1117a0a045a58091012e3e2c5508a1d153604bc54c81af15be0d547a54f8b840607f40ff86b5018202f41308011035e2c5a7c3c5d90b9e116a5a5c28103fa07fc005800717722d8c57e8b4b154e023c592812f1f0b06bc56f83551f262e125a5c20303fe2d2a7c1c20303fe2c940478f7d954e2d2e35a8b4a9eef1b0c3424f6186aa080c0ff828104c202ec7b04f71802e3dbe2f98f678cd617a27b2c3df07da0134193804f0b8e080c0fe85d90016001c5b18b9f15fa2f245c2830f163e0b6414087a10f4603dc752883508ca124420c86910db6139c5e287030be619ac35b4f618016001c54c8aa11e973e4c5514a9f80562a7a7a4c76f14153d0e2ea85c70bf617f42824f3f8d86184a78ac66705c5254e4a982d89e2311940794a9f87da0f9c1f883df005e2a7a43fc4d305d2053204ec20303fe027404f887e9e170d1411840e7895a039a784c349068208c2783c2f31f312276216889c9e0b10cc0258424912322440ae8874939300fc2378fc68a0f0adc2528faa82fb0cfc28b817d13920412281c5070b82140a77dc0cd0766078a77bc33f0d793bd62d881f0910f048c4434ef18bc61774119823105c60b9c1dd82bd06920bc403a4eed8a4214642134eeb890e1132327cf890c9a193c30b88b08f6b01342fb87b49dcb17c43084ee18bf63d42767c61909121132766c4eb09793b262d084969d87091401480490be227a41098aeb1d7308c41e0834100e13ade13d826c9d5b15f42334209801e08241174ea184ea3a82755c26d04de09e413a8ea3852e01d25dbc5f1048e0d341a38bb704253a8613c85f1048e09844f4822d001e0ee4109834100e92f6613d8bd897db17b42504bd984d609b43978bd88227161c5f640e7857e039c0894d8f8b7e118a5fec62117f30f241df826e97eb18841e08b4697e70f241254bef8dd61bc4331865697db226c233839704d916b62d683c509892fae310844d1e462f762128f89173b167c5ce4bd9805a09ec5818bcb17b2085244ac53511292b0656086f49357003c136826b042208545e8839117b91c062f7802904b2012c4d58211010a11f4246870097b30e445ec4be78c3609aa5f2c37d03692f863108b7104d62f761dd8bd9857a01d25e8c215069208425e7c02904aa084a5e5c27b005a2c0c1a48214978f005445484cf178314642824a6780a2299a5dfc029048a2efa152c04d0bee0a941194bbf84220e641094bbb848e17c41088bb7801e08c25d9c0511f11118629a84c088bb11842e5845c8fff00a43ff4a8f8b5a131a125c5ad151d08ae024824b045529ae2fe8a6a828314d40a04b8b8532013430d85f717163b1a5d7c4e90f752eae2ab88a8975309bc1c9826a974b0a2c163826a9553093c5544ba18c3617dc3294b9d8a360fca5ccc47108812e5630f829b15710d9e1b3826c972318845c7c5fd00a209bc5c5c22f04d60ee45c3c34316d92e0e1378b6d04d52dfe2d581f08eb311043ac80de96eb186c14d85f716ea29645bcc3bd03e1296630d8a5896eb16bc2d8865296e318841364b6d85860e4c03a4b69868601d25b2c53b0db52d8612385f10c252d4e117822b0bba2d1e1dc826e9613090413a822f0bba09aa450c04d11412b1e1018201009200a45634adf83fa07fc1bb81ae958f091404048bd840607f445048b9805e07fc10081291e7d228614c80f084532284564808d04522a8a450c00b000e080c0fe81ff114203c407b8b41002a013c2328af70d6a2e04551808f01222c745c281b10a56156419e8b889143080c0fe81ff04c222840798015035e2d0458e86b5011e2a8a450c2610016001c10181fd03fe11945a086b51546023c0488b1d170a06cc2ac84870a562e245c08af7067b13ac77f422984f62d02113c203117a07f444880d9114223d40ae828300aa17541f685d907be0cbc111822704520cf47c48069087222e247ac20303fa080447a8875019e2362536c6730999299e2fe842494b30a6c1374a2f82ea10643b287d694571464510c5a700f1277e2f987110d59276e2ab844e93b30ef42d281ad03d927161628a2093830c3c08e8743043d26fe28c84c30a01256630b85eb1ef516ee2db85b90b76)))) (q (q (q (ReplayFast.packedGroup 6 0x228456f83270d62027402380830c16020204ec4110baa176421c8a7f085a0272065c0d7082217542ec8011005210e40658227011e104410181fd03fe10b45a58adf035e228454283551506223c53f4227885a29ea06bc20303fe00b405e40c98bb2171c034809f0822125c4a2852b044e049c1138adf1efa104425c85d50b8e080c0fe81ff040206bc1aa80d7152e13fc54c84eb111e3b744488aa1104e032414d896681af089c0ff81fd035e0d5456f8f7d011a104425c85d50b8e13fc55d84eb17a63b7204fc3fb013e08a427e8f85044e01444cb80d6860b091c11840d7928a027c11484fd044e2b7c7be8069088e0fec25c85d503fa07fc2e78201001614ac09381af06aa0c140a684d309ca12fc3f6876d1376035c55a8a4315310c1611381ff03fa06bc1aa8adf1efa0fb41f3800b05d20c1416b87a71dd213044dd80d7156a13b454c44fd840607f4450428389da2c9a114c0690886126204fc0690886111c10181ff05063bac04f8ac5011a2bf4550409f80d2110c2238eeb07e20f7c24282a7128a0fb410181fd03fe08042958499044e2b7c1378f7d06aa0c9c1148a9715760c3c76e84fd0d1e057c04f809b111913f60ff820111c6027c4634229811a08a4558428380d2110c1418499840607fc57e428396be01a4221894507da080c0fe81ff07be08042958aa5011e2c8456f8b81093206bc1aa832705062be224ccaa5011e049c5904283861e3b74347809f013622aa114c00b000e02341438b1f061e2a62113c227011a024c54d4227952e023c55f40698c4201a20e0c5f70536193206bc08d01ad032e04e8a9e80d30fec4a284b90baa171c1ef800b0a5623d403480cb0a020a0c0e085f10bde17ac3288b0509da13043f28ea5044e08a43488a13062a2d7a114c5d907e2196427682290c4a2f7a114c1fd0402288c4d8815d11f1089e0fe8201145226cc0ae88fa83830fec47a8069050617542e389450972140429582270196173c1ef8f7b0bd213142b18667160a061c04c820303fa07fc00584ed09821fb43b681c1174e3e240078015017606bc1aa8a430451070600584ed09821fb43b687e51d4a0f9c2e78467040607f40ff80071dfe105c24c8b8d0626290c27e88af12f624ac5148a27075a166c2bb81c08e8f13b476e428387da0f7c195832f0cce3d1a065c4b905062b940498b3715be17542e383ed040607f41ef82010a020cac58784fd104e1d1c065889102ca21ba413c20303fa0804063816d11211d1e0fe820111ae05944d144fd840607f427e88ad018e25e227ec20303fa032c06a8888850712e42ea85c707da080c0fe85d907be08047c58ab901e613f421c8bb1152a01347c9842d065e2c3c503899902ba23ba113c945040607f42958747128a12e42ea85c707da080c0fe83df044e02340498ab515362b7c551850106562a6427683130505089e4a28a9701af023c55f8adf15922b9425c85d50b8e0fb410181ff07be140455d832b09da0c4c7c14069840607f4034828101ae03dc570406991ea3e441fd80690bde3e2c2f48875156501a6295894511ea3e441fd820303fa01a42f885e9104e089c02680f2844f17542e3894509721404295800b000e3e147c98eff10ea29ec54c8a970196089a43ac9450972023c0468abf0aba2b7c33a4827958e2d5a034c2030402002c00380691f2a2ae47c984c10fca3a9474e84170856022411a821d15420234562474791423e2c55c80f7050201a67ca8f9307be0fb419784b90baa171c27e800b000e1d1c26087e51d4a3a740348b77156a2c3c5e9822080d3080c1008007082e209c53f806700d221d2413c203000e209c5508a8317a6019c4574f9587be0fb419784b90baa171c27e820303fe2a945d88af916be13b418a8f828e8f12e42ea85c709fa002c0038f9517622be45af84ed0e8d3e561ef83ed065e080c00580071f2613043f28ea50ece3a7410e8aa115e62a0c5e98417115e01940b94f9389d213ac5874f91840607fc35a8b5691eb0fec4dd85ed0bd214ac4a2866d0b9e171c25c86690ac623d425c85d50b9e080c0ff84e507ce0fb410086b51e030c140a648f591ea3e2c559808d15c123d633684b90baa171c0fe81ff00163c044ee8f7d1f0a13fc47a808d157613ac26087ed0eda3e445e9c20303fa07fc1008bd291eb3e1454b8a99097217542e3820303fa080400584eb09fe130447a87ed0eda3e4c448815d0196268a7c9c1fd03fe002c7c8cf8705b13e16552808d15993c06336820303fa07fc00580071e022a945af8b81011a2b3407b80f3050200540d78af906aa3e4a780c66d097217542e3820303fa07fc1008f0115422d6c0468ac501e600540d784ff15e60d542758bd31db93c0633681fd03fe3c047c28f8786aa3dca7c2c66d1efa3e1406b8abb111f13ac1878edc81af080c0fe80d301ae03244474f858cda3df40058007163e0c3c54c808d15753df6551808d15913d8621582350c253c0625c85d50b8e080c0fe81ff0402002c07b80f30502003c00a81af09fe3d8458684eb09821f9474e8e9517a71a4c04d88909573080c0fe8f00928b3df42f68ab90c420fec7b38bd31efa2ae445bc62107f626ea04ec20303fe027445b809b12893df67b88ab90b8e0fb410181fd07ce0fc41ef8f7d0126023c54b8a1d1f1622842ab8ab7098a3e1455882a10912) (ReplayFast.packedGroup 6 0xab432b471f8ca2131c334823c8c7717641f8863b0cb11a6e144818d0756080c0fe889302f207cc0ff83e70bb2173c1f8869b05560adc4b489b50efa196430486230c7a18ec4cd89a512362fbc251859908ce1c3435f879c8d370a240c683ab040607f444983830c4e07cc505876f09e2266c34d860b136d1c6637a89b88d370a240c681f307560e0c142882d0d8113c6032817e875707f43948727136a181c4db43598cfe19f40a642d380c60acc7a4817e851307fc144895103fe173c1f384670cae198c42d82ad055f187c37842ad8b8e0f7c36e89bb13450a260fe81ff12260eac10188810c4e1764379838506b2253c27886eb05120abc15582b7123e249c4a6863b142d0a2637986eb0a2e0cfc39281ff040622040fe89130b8e07cc1ef8285055a20b440a82d30d7a1a3432886230e323c5c4a686390c76251c49380cf05110d6637983590b2f1bac278c17917d10d6637985d50b8e0fb41ef83590ca213142e986170cc61bba1acc6f303fa07fc489862702f21a6c34f892d02ba2c4c11ec61f0ddd05e62e381ff07be1b340bc84c5098e17cc11e869b0d3e1a741ac84f10b2e063442d8f2a8b2f07f44308f2a89e307f44c78a47140205b458243598d9a171c1ef84c50d1a131c2e783e708ce07f40f982010a5a14e4299835906b61b5439287b3031e165c4ba898d0a161c7c3a984f08f6707f40ff89070da724a40ae8b0486b307f40ff86d2847b05e42e783e70d9a119c0fe81ff047a0d64369c19b03261b4c48c43598d9a171c1ef84c50d1a131c10181ff0e420d642cb818f10fa129424e893d0c7224d21acc35906b51dee10181fd11160adc4c8472183fa07fc4c9818f127d1b560fe81ff1165165e10181fd1116129424e89910c72262a1adc1fd03fe0804464818f11a50d66299852d062f07cc1ea423d8d9a171c1ef8179098a1a3426385cf07ce119c0fe81ff047a0d741ac835b0daa0c5c4a7818d136d0c5e313868d040607cc0ff8727067e145c35e8821105220b43d9813f050a1c841ea877b031a166c2cb81db1102251c4a583170556191c35589208ef7188c10181fd1126141c15589b50c7625a2390c623040607f438c818d1126141c24e89b50c72269238cc623040607fc4408507093a253431c89468dab173c1f386cd08ce07f40ff86bf10b62f8c367c61b13751afe0c685771371189e0fe81ff0402236c0c688ce87ab1c9c19f85170d7d08f6311820303fa07cc0ff8201131e22d4528893b11d6293c3928577067e145c35e8829105604fc2838a4d0c7228fc2cd849d0ff905e62e783e70d9a119c10181fd03fe1764100891b0e461b54367898f116a294449d88eb0b3a15dc0bc823d055e0adc15982ab139e29344e18849142e181c304863d149e28ec51f851700ca128c06783d4847b07fc49d85cf07ce1b342338a510aee0e3c0fe898f0b3a0edc10088eb040622d439181f3047a0a144168627149a1c6452786051476128c28a82b08e33080447585170d81189e0f98285102a080c28388b4847b07f44c7859d040223ac10188b50e4607cc19d833f1386293c3038a4d094a182c7d58a3b102614543fe41798b9e0f9c366846703fa07fc48d86d50d9e24ec5288577071e263c2ce83b7040223ac10188b50e46171c0f985d907e2188c32c8a4d0c4e0adc2528625109228fc11e8491092a031438c87210e360ac43a68817020a05e40f147198a161454523841b14750c66082874d0e3108f62e783e70d9a119c36a86cf0bb20fc43118659149a189410188b5056e189c38281fd131e07fc49d8a51071e16741db820111d61c8c0f983df0ef60a9c10b823d1386088c500815d06660ab43d98318847b0adc031833b04791dee3118203116a17641f88659149a0adc0ff893b071e080447581fd131e07cc0628f8b05321dec5d38b6b1da6057c582477b82ba0ccc3bd81e28dab07f40ff86d50da22332367c1fd03fe1b3c459c8b313292a6600c85e894570d0419748d791ae01143eb8414944f3bb403c4a238792190c15385fb0ca1284e15d827e86c704b41b182e4940f167c27f417183f207d427581709367186c32649b18afe074a4d1c4c512b219424ccc5ab03d925e6310844c92cf0b1408b49458126048400648fb8c360a8413748f9824a3e7a47ac7ed098123be7cd8b9d1449235e022800c8f77025c3dd475988e20a1c3ac48ab884e12a47c44885910a14e47ab4875889e129c2284827806611c47e147b78fc21102170c377005e0bcc17082e50bc62abc136821305760f0413c8b688dcf16c426246b180523a9a347c3fb025e27442ac85e309a1111e14e828d00e90d7e09682e506820b9a19ec61d0dcd08a61dc8215170e084a03ec09708da01f474d4227894e19bc324866f115228ac26741e18c32114206bc0251d4d032e25f8f130db1032631083d906e62ff45f7409f87560d7c3db81e0800f173c0ff81fd0b8e251425c80070ac2157c1be8f72813b004405e406984420b64005c28106aa09ba003c52b128a01a404f809d08ca002c0038eff09d62bc204ec09f00d2110c23289450016001c29580d70192032c04e8eff09d62a6204ec09f00d2023c23289450016001c295809d067a2bb204ec09f00d212242218465128a171c1ef800b000e14ac2ae84c71dfe175425c84110b8e13fc1f6820303fa0f7c10084eb1f26)) (q (ReplayFast.packedGroup 6 0x26341ad80cf0e42145c19f8203111621742e383e70bb2173c1ef81530ca2131c34686a30d7a20ac16989870836296c30e89bb0cae1bba0a9c05703fa264409f81ff120e15cc101888b10ba05e431181bb0a0e1b544058fad02a5041e2ec83f10c721962067c19503fa015c42e813f03fe05f408380cf0b1a16444c683a7123506560fe805710ba05e40ff83e70b9e1c8c3928a7912361c9c4ca410783fa015c09f835b0a2a261c0c786050ef607f40be82031116182c4ab80630676041c3af82dd047d063e0fe8203111607fc48385d90b9e02640528463131105f60fe82031116129425189910c0a261a067c13f03fa07fc02b89070ae607cc3fe8841027e07f40ff8057120e15cc0bc81fd03fe241c1f385cf0402054c4ca83590cad015e09f81ff07ce173c100817d0cae015c1ac872080af07fc09f818f019e164c0fe805712361c8c2e783e702fa119c5f7861d06b60cfc28b820303fe21f449e84a503e617642e786c110561ff42b7845b126505f602b859682f7209438640cf83fe015c09f818f10b205e42ec83f10cb206ec02cc6eb17d1015e10181ff027e063c43e81fd0bb20fc402b893d0cb218ec31c892301ee033456c405783fe04fc0c7885906b605e42ea85c707da0f7c02b80590e421dbc494815d16261c4418c40598c46080c0ff818f10fa129415b87290b260d6c0f9851700b207fc42c85710376250202bc13f031e07fc02b8923040621f42c9835b0b8e0f7c32884c702f61a343908517032a15c44a086dd02fa3bdc35386a9104224e4494881702da3bea02bc057027e164c0c7835b0b8e07fc1f883df019e1944263868d02f61c8428b81950ae2250436e817d1dee1a9c51186a9104224e40628929102e05b40f14195827e0d6c10181ff031e21f42528593062d05ee0ff818f10b20d6c3b786d2819f080c0ff818f10fa129439488590b260d6c0f986230c7e190c3238935019e05f40bd87210ede0e9c494893902ba142c41d417b8a2e05ea0bec1ff10b20f9c2e785710ada250449b86770cad05ee10181ff10fa129415b872903e601663fe88131f55015e10181ff027e063c43e8859032a06641ad817903fa0f441db81dd03b20ecc1d7891b124624a431d876f127a1c84252817d00ae018c02c8ef3123a1e443a9822304361c7c5be863f0e220ca209fc1fd03fe04fc4c7817b149a06f41db83b3123618ec4eb41bd83fe04fc49d81fd131e21a42ec83f102f6293432c81bb167a0e3c2bb8623040223ac1448a4f0a2e0cfc1598203116a05e40f981bd12361674386884b109a1ff4142849d055628fc31e89d6837b17641f88659040622d40fe898f03e618ec31c89d7147e0aac2cd849d056106ee1f385cf08ce256432b417b840204fc4758289149e145c19f82b310d207fc49d8203116a07f44c781f307ce173c15b84a507062cf423386570cc606f40bd8387071606ec4fc89cb13ee015403189c30d76077e2f88ede837b21a40fe898f03fe0edc156891a82f7077c25282b705620f5c0de876312621bfc0eb817a83bf0adc0ef4383856e145c19f838f0706077e0ef81db07ae24c40bd4383871e15dc25282b70a2e0cfc15881d90ec10a26159813f10d2080447581ff1276080c45a81fd131e05e42ea83ed03e60f9c2e783ab05120cec1998337138628044fc86070ede293448d84a50b3a0e0c32b85d30c162cf43468a3b0aee14543954383840223ac0ff893b03fa263c0f986810cfe291459e85750a222b02159c13f10d207f44c7817903fe0f9c2ec85cf07e21ca4391872514f2293448d8b3d0dba196431b8730851304fc1e783ab0512080447581ff1276080c45a81fd131e05e40f983e70b9e0f5c3de89311f5a0e0c4e180630efe29141598657167a13c62bb8152870704fc1e783ab05120e0a1e7c86903fa263c0ff83b7075e246c3b78a00875707fc09f893b03fa263c1f385cf070e0e3c4fc86f716790e0e10088eb040622d40f983d705a6182c51d42d39262145427842b38cfa2cf42bb86f48513080c45a82b3056e270c3038a4c827f05e410181fd03e607fc3138289031a0e0c4308893027e16cc2dc85b70a22142c28a8517135a26bc4cd89b705a60e9c48d83ab079e0a1415982b712b618244da43cf83fa0cec305895a875717541f681fd109a210c385868d0ba619f438c43a78baa171c1f683df0d3a0c664d185d285a707f443081ff074e0eb44be876f123504fe0fe8289031a080c44988610706189c0f981ff027e256c03182b306760eac48d8319136a1ca416983a712fa1dbc4db833b0566018c0bf87710f323a62169c33b05a50c6610181fd112607cc2ec83f10cb218e431d89a501ee25a424e89ed075229cc18c43ab8c4e0cec10181fd031a224c1c181f30e460eb4169413f83fa0a240c6820311262184313817903e607fc1f385cf07561a6c1e78333067e0cdc4be89b712e6181c4da84a50ede246c09f868d0d4226bc2ca870b10961ff435f86f78cfe195a09fc1fd03fe0634430876f1236080c44984a5070617540f986f70d7e26e43758bfb0dea20fc420813f0ffa1c24283476f8baa171c1ef869f134623da34dc289031a07f4430817903fe1a6c1d483a7075a25a44be891b04461d4c38f863f0ede0ca62e383ed07be131419486710ddd1dbe3888be88e3f171c1ef871e8ea70f9c2e784670e4f) (ReplayFast.packedGroup 6 0x288237fc049046107ae2d281ea83e30f1c0f846fd840207fc0a443a789e610c41d346f985362ea237bc5c30ac91bd62168a7c8dcf1c0c35746bf82621afa371c537087d1b7614d822e8dab047c76646d382521afe19182e28d7b121422888ef08991aee3ef8eb2856b3a5c15a84188d5304c417146a789ca148c0a446a38af2160422746a18302021a34ec09712911a6e2a585048d0300ac0a7467f88f2115c226467d88320ad4260449d86f20cc2113c557093a089c2284679809610cc21346778a6e025c760464f86ee1e6a321c12b1d51190621780788c7f0df4378463b85b2002c74a42b384fa0aca31cc35d0a723b7231bc45900f1189e2b180568c170d7429c8ae68c0f2e74228433d8aae127422c833c8bff3cec79e85cd8a3e108a2e2c1491e8205422dec485075d16ee13b828f04d516e63f484be83ef1ca40fb45b7812a27222dac04f178d16ce02089c08b37010c51745978e020eba056c00f0159164e04b8bae8b2317d4327458f824622122c6cb8f14d515d604a87fa8ae7015c2e24571871e1be20b8c04302e10b8609682e08157007c055456f852e2d4a2b4cb9114d5159e1458b08883b009420e453180962002081c5ed0205033e2f680ce8a5f01343a545178ce62b2a0e0c61b03810a965c582a48a23167c4df450b85761df2251c5ed0b99127630e89da88fb19a478c43d78cd2277a1eac29b17410f4e022821c87a30ddc59c43cf8bea11f21dbc3fd13a10ed6310844e850b0efc14243b38bfa2eca1d7c5ef1e090eae1e586e687530f2c77a43a78bfa2c421c5cac71d850e1e0988a6c8707161c44d43678c4209ba1adc67313510cc6339833086b3162c1e9433f87f63cb219dc52b09ce1342194c2310466090c1208ea286331744231431787420b762c1846685a70fe47a642b38c3e0d9a158c361088d0ab62b485bf0acd0aae1c6878c8513199c34342858dc6092e2d184c682ff0194251817f0b7907de25281f70df9088e04b853711f107ce27587ba83bb17ec2f441d98dde1bac334824a837b080c0fe89a5117e03344f241bb80763f0a0cac5f31285064e33584f909a1063e24481e082fb04a4173417b8e0a1a620bcc66705ee2af20a9c2710a1104fe12c8080820f0964108405783fa07fc0d980571659040e361860c819f1b0c307405989d22bba02bc20303fa07fc0bc813f00ae066c0c98879019e245415b84a502060164311810712360eb40bd410780b2188c08181ff027e015c0cd820303fa064c43c80cf122a1294394885103e60f9c2e781530bd6141c40987fd0ae215b448c890f08ce195c36e867680b307f40ff813f00ae066c0c988510b8e0f7c02c85dd020e05f44dd865082fb01642ee810303fe04fc02b819b040607f40c98879019e245425282b70e520804462817903e60f9c2e7891b17de0eb423389190ae20e1437a8841108617c42f787fd050a2df45da850b0a2a0cec19980e0820f016408181ff027e015c0cd820303fa064c43c80cf122a129415b8729040223140bc85d507da0f9c2e7865702fa246448d8571070a0eb40c785170bda174c48b405982f20f9c2e781070cae05f402c418f83fa08040ff88c50baa07cc38d82b1108a0ccc19f870b120a245c34688f682fb173c1f386570e3d054e0ff81fd10a20804462850b0a2e24441d38916820f040c0ff813f00ae066c10181fd032621e40678915094a0adc3948851040223140bc81f3020e24642b883850dea21043fe85110a16145c4878911122e1a041d3890312360cdc2dd41078b9e0f9c233813f00ae066c0c981070c3e2fba083c1ff03fa173c1f384670cc6214436e85e8820704fc02b819b03fe07f40c988510b8e0f7c2c685910a6214bc2c78911123624340be81ff027e015c0c9819b03fa163c4868591123621441f385cf0c82040c1c283811232240c33c86568207015c09f819b032607f40ff85911236163c486864712020ea43118201118a21442c68911074e245c19f820310f2033c48a84a5056e07cc78b40cf827e015c0c9819b03fa07fc2ec83f10cb2033c2c8858f123618e448640cf827e015c0cd81930206033c0fe81ff10a217641f88659037624641c285710e4a05e40f98ac0820707f410081ff118a145428b89090c0a245a067c05703fa04fc0cd819303fe21442ec83f10cb206ec48c83850e4a188c1018879040223140bc81f30b6a1274251890d1212041c31e86051236240448b83ad05560cfc4f34057827e05e410181fd03e607fc1f385d90b9e0fc41ad805710ba241c4458195019e1c8419f81030b6a129424e84a31322262c4c38659020e18f42ff86231236257c36a83b505560e3c4f34103827e0d6c06787210a2e07cc0fe81ff00ae241c2b981950206246c2c887fd10560cfc3604103827e0d6c067872103fa07fc02b89070ae6171c0f983df02a6040c328868d07a9040e0ca813f06b6033c390851703fa07fc02b89070ae607cc0a985bd0e6e080c44581d9131606f431d895f055603440c78102837b07f402b8623032a04fc1ad80cf0e42145c0ff89070ae607cc0a987fd102606f20ecc623032a04fc1ad80cf0e42145c0fe81ff00ae241c2b981f302a61ff44098107037b26443bd8faa82ff1dd40bf417d8ca2131c35386a302fa18742f4417d8b8e176424884f91771054e02b81fd027e163c4c581070b1a))) (q (q (ReplayFast.packedGroup 6 0x26e423284770906359c29c85f9002a04645868b0b19c235a44888093129600f414380790fda201c39c88f90ad612fc318862f1e4a165426a81f701b929ce08c8d5d1a762c340438c2f006e19dc22a8bd9191d0c5e6b185e31a6e0c0c28486c3062e276a536c5f900321282271c30309c5189e1ef85cf07ce0dfc3134827812a209a52fc5371c4d296e6a185f9002a004469b8b051319293600c8a4d075d29463c8821e949f16a426349718c2e25c2069c6ed01a620ba526c6ad1375275e2fa89d6948f0c9403a495b8256256a271c4e313b5282e049803b03ae282c39e49b9802a26e2303c4250c0e3e2248bc53906ba1d26049803b03ae1d2439e46ad8bc6177408186c30836245c35641038d86040c30982cb112d291608c803d01263bcc48d4a3f96ee2f6465a49f58fca1fb474e876d13ea28ee50a8a1890b7008c42d4a058bbe0c0c5024a3183a60532517c02319ad288e774891a81a7034c0064a21824e3642505c76902e91dde1ae87769403187422847eb84f21faa4fcc5cb0b8612bc2b1844a93ef024464949ed89da1c9c5214245958e09122c6c29b0c3616324f2c66113b5277e30e8f5093b71b0c34346079f16121c3038eea93af121430c86bd1f1217a43b185c70baa2bea2ebc01502323bcc38387a70bae274616c89cf85020d541b349cb846a0a0410d49c984f614224e1c9f51383285416a480d85d2203410d49bf84f608524dcc7631f1126de0938d80936b049c6be49af8bd226b63318e0493531b0c35649a58c3e09ba4d1c6711e3504ce29d843e810f09647cc8133010d165e12c84331606165a4cdc6c3042a26663438317862e1a124cac42f0cb1264e03a844706e209a24c8c36504fa09a24c7c6711dbd09165df8aab048a2bac118821305760f047848074931b27a412382131d7208424c5c315043d245635986ad122a3e224c4c61b17b1261e2c3846292fb2f6413d875e92eb00544b9c8bd053216322a2c61d0a891af630c86bc92bf1bcc4af496d94be1a1a4b4c61d12e1257e174868886330c64280495b824e36924abc041061e28c24a8c2010b9e0f9c0ff83ed0baa1394780494f86aa0b624a6c4c70d6d252e01e89449293023c779891e89930c3c3fc448b84f624b475b41ef804632820d5c1ab03dd0fde03c83f709b6132223fc48b08fe01e24a3c4fb09163e223aec75d05b1250629b87ed0fc21e142738f8908ca3aca48fc041123d24fe2ae844e927b049c673493b84020f9c0ff83ed1e0118fe5f9855d0c7d24e60478c788e5f005439749378252370a2a8c109017915163b085510a8a1dc241fc03b107d24d60948e3e926706940b682d88e931d240d241ab802a23ec150848d035603e2498c4330f7d24b613583551fbd24a6774881c8ec311443b0844e921f075c7ac472f9dd6121c7c5890e826f09ec397813704d5249e2438f8b17d5248e00a84850d7a11342e785d903fe080c35a846292432fac15f8568923f0c3c48d491d861e3b62221c4510886113248dc11900d31e443d3806883df005424688fb03de0a8407c83bd133124660058220904b00542448824922f1acc48ac3c5151d110e2218a67173a0eca489c31302f5244621884f5084d243e5ee84508dc7025c37147b7812e11bc42587b6921b11bc4b6490986e609ba483c1271b15241640c82d8920713ac3c247b5849e1ed2480c4c102ea066c16c48ef825634d2475c12b1abd236e0958e7291a704ac6f648cf8256049c6d148cd824e35ea464c1271b5122fe0218fc50f9d22d63f0843c9167008c64f485d82320c3c31d885d0fda1d6c7798e97033205d244dcf030f9d224e668808f1b5118ee76a876d0c75222e2d781ec910b1c443784881811a339243ec08f001921a63e78bd50da9219e1cf826c90bb1e443d3863b823218ea42dc08f1de521660468ef28f971f2c10f475d834a1d743d34851807e3cd420a47ff89de0c4c2cd42bf85021194045420d850e022a0e7c0431a5904de09b81cf054d04de13d8011057e0af435a81370419073e008827b0ebe00542b387ff018604dc0e7820d048601d23ffc8430ffe0bfc03a484d8aba114226bc4d7099120964128450856b0c3c15a481990321e8215ac1750ed21d9c3e987e50569212e01f883e9093042405d484384aa0be410648419dfa12f241fc093001920ee18e823281bf005408c8e930ece037a41cc7d70fda0ad206fc0df0f8a05d2416c1271a5520ae2758f310f9d20a62748416904b23ec150882193b203e240ac039085a1052409c7e51dba1d9c0cb81748f130c4c3c4480b8eda20e2400c37904d916e629b80970b711bbe2df85cb09211a5634a86ee8ffb0c8c46047fb89d6010c20c47f3878e07b23e7c4eb0f9d1ece14d82328f3b16fc2e484fe8f3709dc136477f80ea3dd42ea84fe8efb1684538477b89ce0eca3bac1c502951dc631b807908ee11323b7c4a708b50e6e007804b07351d8e228844d0b3e15ec2b14761890618da061c0bb0fe6030a043c015002210cc043475f83fe080c05d471b87220d6a1cdc39b07321c6c1f2839b0732045405d4753823e1d2e27580431dfd1cde126822c8e63092403a472b864608b2393cedb09791c861e080708e3f0f741f5824915ad1c6e06184b301751c661dc80748c6f115c31b470d885a219a385c2330fe208ba381c3b9077629aa380c45110ea) (ReplayFast.packedGroup 6 0x38f41ae8539010e00644af86cf10d6008c41287471aa121ae30d8ab10e8e2be44358d30956337745d889891989257e08c8ddb175a35544af8e19131224cc0118cc2951b186c00a86f9053617dc1378a8d0465209630d81191aae386c5558933104a025c72e495f8c36025c0498e5b104a3422141c129010e0a0c71e48378f4a20dc4af82d685070a0c31085dd06ba021c00a8011023235445d38dd71cb239944c68509012e385c13d893300463302141c35d0a72021c00c81191aa2398c73289bb0506399a356c5f10d59257e4af86d89557355c3a48d0a83bb19840ee4a9f85322ea454f4aa59bba1f1c18986388e8f0c4c3a34a9f9d8e2304546c3b906fd29e618984ed141525d633685ed067d24a629c85371cbd236e127852e919f2ff424d486b97b2322231fc08d1905021e25c85ef010d083631f8b5481bf01044358ef2810f04a409b808714f204dc72884d5149a2e3400a811909da233c49488db1c8a39344938beb1a0a119401d81d70126083438380df1c1d24a608c87850fda20fc34e8d05008225d470748cf89da0464310861b0c3e39147268e5312520c544674a79825229e409b80878042021a53cc129026e005453c8e0f09aa010454680190942394c00a81190e7a1ce47738b2f149a06242738e4f1f1219842328fe7067e3912546ca4d012e024c72289271a0929e609b8217119d29ce29b8eb294bb280c0bd40e7845e039c04246a58cc21b0c3524a4d824e365a522c6670bd1236e00a8b8d0d7a3912043cdc9010e316a467c01500222e34707898d1b9113560948d4c865324b413641f790161b6a09bc5ef03ee008409b832883ef04dc46781f7148a0c3c00a8ded09aa025c04988db124e345a0fbc1371c5207dc09b82cd0d5a37b226ac0410022046426a4a45826e23aa4faccf91e9e33d2435c4ed10d5246e1e5865090d71d6c774882f033213023dcc6211ab51cbe1ae8932826f17bc3dc813703ee046469b8041061e27d427688cd10d6246c3ad8ee9105e1e140eb8de30e5e33c2435c61b10d527d60fb81371bf527060108c488f731ee409b8db8937318e45058d0090d7188430f8dfb1bee378c6fe831309da24a23dcc86b0f712526047893d89da0c4c39e88f90ed21e940ba819b148521ae09b81f7119a21ac6fd8923862613b431c486b826e37f409b85fd00323b7c3318df88f87049c6d547b99a6e04de2f781368baf00f404982258e863b6209bc2250c42005449381f710d61f0c3dc8041061e248c09b893d03ae024c2eb802319a620bc3ad891e927b010408c8c7d00462522491c30f0082004408c856b127a2474143878f163e1e941aa82d51d6e0ba410982351246008c04685b29247049c64a47b98f8607dc112886b002a249c31081190f7238c467d8907026e0c4c2768caf0046282a3e1c1f7044a21ac4918621002a249c6b28311105a337c09b87c292471ee46a1486b8c42248a403c3111db11f0e6458023148908962f7822489ab1cf43d289c10b65089626a886b03ee089400c8011023239e427687c3024e13046d08e770a723d3c73d422590d613540fb82248f870c3c4fa42258082046411287c3012e201c206840b0c811f0e08c84ed061e00643e189b9012a024449e81ab0ad624a4317861f1e9e296a494c53502f624a42604225824e021c112486b90d6388426a886b03ee241c29b8e31062613b43c286391dba1f9c7198355165e187c75b86e30c63115465744d58bde356c43581f71a86005441680970a6e1efc31884d513730c440088119004200dc77987910f4e28ec10f46319a9226e401b80210c6126e62198c30844b31b46d58021044921ae2fe87b983ee0b34356c015002229722b3c2470421142e00a8011131a27a412385d90422142c06744e380421ee20fbc5f903ee138c19f86611d0513ee0eb81a483ef07dc01084e30653234c0438c6683ef07dc27d84e30bf2006408c8bcd11b6025c2508e8506ba24cc7148ded002a00442b387eb065113ee46784e389c6008401184fa8c8314dc43586e289f717e400c859509f619842f485e30bf2006430d8edf149916566358c4313923032271c1f70b2a17e400c80150022046427185e90cd21984320872f1bf23a3c5f1894b131a0d744998e2e8c8317e400c81f709c617a433089b91ced138e27185f90bc60cfa271c5e30bf20064271861b1dbe293427dc0871bf1138e2f185f90032186c76f84e309f608943568c6a89f71ab473b44e38bf200542128f8909ea13ec320822518d6310c54684e28c8339dc6f18bbd09c7138c3204a6d806a31c252dcdf917c62f646684a4797d237f45ec8cd49373025c40380410076346c4ba8e2e92c3010401d8cfa9297024c68d493380820c3c4a9465f806a258439e88f90ef21e9449943298652197c52342258a6e025c112491585b205ac0d248078a6e18c22cac5f9003216542f48661119118c600a8119001a18c23e1c8cd024e021c61b463191f21f843e14225806a005408c88f912c2139c59782248b2b17e42ca863111991a962fc89148c631b342f18011024e1fac6d486c30606138c23386848b2b1654317c1271b5916562f180191dbd15ae0938da68197221c06587e70e4a15c43bc81a283ef07dc0108d3709ab021c61643178d4a19e20fbcd5f14b617e400c801514da20b40c383170bd21984539872f13ae)) (q (ReplayFast.packedGroup 6 0x21c06584d509a638dc7038041099200bc11182e90fd6053c0a884e7042608541a7867904f61cce79d85c903a51cbe0138ea689ab14dc04b812506ba24cc32f8c530866012c3df40cb8a6e025c09284bf0b721f9c3f680410ef21db40658e368343068426984d4828f051c6ef46f3812e049436c86e78cc214dc04b81250dce134c4ed82e90992387426ac35d09a9132602084c88dcf04940d085b90082387236cce6f0e5e386236bc6c300a227a41238b61019e10bc16041038bda0ebc21981028d83004c00b886a85f717b418780410c3e128400982fb0c76216c1aa87910f4e269416a828110191ab6297829905462e0a34bc0211bd63194346c3030c1709647cc41a18d8619841ae85390bda0494443860b0fce1fb417488350eda068416c86f3060e1b9c36b463b8046023c49946078042312a2c9c487009e181a289c35d0a720494049890e8a1f01441fd833f0616198400d8d2317ee007449040e7875e10cc127802701cd135633089db104a0ba437982d710161b621d8c3fb11d10e2632f808f18fd064624381908617013c49340cb86ba2452043c087019620b2043c0cb010e135217dc97d197d0a0e30f897c83870bec5e740b597b23312043c0b50c3e0a0c043830b09d2070c28785130f0a1f94752870d0f020e2423685928713032c05a83b10711144e34682cd01961ab46a0450f819634da1d8c0191e9e25642f88d448713351c6b48c2f0f6a3382141c30b0622021c141863b0fae100c4f7433997aa105a0e1c0870616070c06580b50032350c6b185f11e9d0c2e06580b500320c246b242eb917a0a64763852f04d60dcc1268b6c838713a402283110c7620e2043c0871aa2032e0e180cb025229320e1c119038613ac1c482cd01960ec4186830b0f4e20741898a430d2e0b5419c838105d63d7441186c10a26143c43447258c3a24fa2cac61d10990e2606580b50762187c00c8ee107110ec60e180b502320c3c18687910f4e3a5416c82b985020d544d241c38572032e05a861f025204641d88171011e02d40f98725038608ec0658dc882e307cc02184eb02e220ca065c0b50032004406586631ef60c0c10982590c021a1c2698869085a16520e1c2cd0232167439981c31c611cce00c87328e4b1c9405a474b83ae0a1c42847338be21ab44d747278ed2066c0ba423b808608ea2cec04309d60c4c49e850b033a066440c8a428a17010c27588131d2d0ec605a80870032005400887250e4e134c20683b100321674285893509da3dec49b80111c2e0c54502459d8232385c2ce8e668e4f021c05a87250e4e04a471e47278032005400887270763085c2f88f7b07611c9e08c8e6709da12f4774891f1c2d1c9600c83088d731a2434182e90d720b5439986968e1f17ec25046db9b6a2d7c5ec8cac8cb3236c630462f9bb62eb45ec8cc28b3b037c48f450b82523902184c5ed1ea10b3e274850b097a1f943f68e9d0eda0b3c50c40b5861202d4317457184b228d22b5c30f05aa0b64167c2e9059e084c11a8ee28a1713a4393862888d318846f142a3864a0a8c11941f98c42374a0fac1f503f205ba1d8ce191bb62eb44c64389803226ec4e3430b87622882184c309016a04a4526882d09d60c3418587910f4e20741c444058a6a11b43a543898bba004408c861b119223342b589130f86142c483830f13850c2e09480b5149a13ac186881d123e0e24483830b0762244c35689b487631ab44db4389803226ec464430d9e063ba43e784030da90c2e2fb8015151a1ecc14d826f045e0dc43f840d38eca3b5406942cb8c260b2c32c4309816a0ae604381271b3907ce206840710d105c620188be828f0c0c0a38c62816b05c405a81f3081a101c4348d6683e702d40f98d66850701142748311144604d20f9c171016a0a0c310861b1d1639ec23681f2850704a405a8e5302e2070c7198283011e291a141c04309d602d400c81191f8e24f447c84650a5614dc7918e7f03ba3a02139cf031dd21f3c20286d48477025c3f489028387010c275885c82e302d40438e68820318640ca40b5816a135405a82830a7204a408c84eb008620ac0c483ff08061fb4320887d01963724284827b1975032e7248cbd1b9a2e4c3108bd8816b0d7429c8119016a000c011840d019502d60b88101016a0a0c094835d0a72061c08c8a8d1ac2070c0f1c4e9164d070e2f88187151a35841ae85390232078c04b87b708da3f9c44a87dd09a620dc2f18661153e338a0b8cd63020302d410b828302320d7429c84eb1d2e1fb43b682d70fca1d9c0b8804310fa1f9c41a87790c720c341858747020102d605a82830386350a0d0c6611eed02d6141853906ba02d4022895f038604640d084bf081a102433b81e380321ee44dd8d6483430d743f387ed0ef220d43b6887d0db21b6c16b82d90e4a0e242b883b106120bac0d181a10f56024c2ce881703c5070e1ae853902321d1c2758043111e3a5c31c87e50fce1fb4185830d0ef220d43b6887d03860b5a0edca3f1b7d070e08c876702e213ac29c81019fa21b64391838905d61eac3d787b11eba21143a687990eae1e0c3de81c30346068404981db0e1e1d2c415827308d218ac312842d020208ec15c4ab18cc20cfa43ec02310f9257e6b1828306ba14e44478e2e90d717c44c648258cc21b0c3414283830e04a40438283151a) (q (ReplayFast.packedGroup 6 0x32c0cb83f90552256436b81030341065e0658661028e02d472c87ab0f31051e065814705f60fe42f78f4f032e17bc1ab8031008200d43df84d50866315a1abc1250b72102433b4197816a065c71289231c4d065e05a8125010e065c31d835d1d010bee0a38e67032e385a0a3c0cb0bda051c1fc84a10553076c1fc8661016a1b3c0818e7b0f5631ba0edc1250f29068633080b518861eac6f14147819602d409281470342076c3c180411c2d076e17d8e12834336d46e980410f05051e09286e71252068472f40cb816a021c065814703b601441fc85f1059a20b415486cd0a1e0c5e12389e904620f0414d832b1e122edc1078b610c1e10bc50b42a98f72135474741db828e076c0654147819602d4732805107f217c438781470716082442684d514d9051e70384d51bcd032e05a80cb028e1dac74684ed032e088c71141479c32065c73640cb8bda051c1fc84a1016a032c73b41478bda02d40928e5b012e1d5c37940b5830e049416682a9016a17c40a3817103e6024c047859d06ae20943108a9f101d051e05a83fb010e0c5c1c4801d004210341d8856f104a3d140a38513183915be6308c47152601444354389816a0e2441283170be20aa40c38125059a188454f856f0cbe13b41898a0b0c72347a2b7c621030e0494166881909da0c4c505863910450e2605a85f105520fec0c382cd0972188419f86750d9a0bac1c4805113ae143c12382310ade0cac1f68f09176e110c107860f08ee285a287c12513ea29e47024389816a0aa40edc6591cd902d61548125016a04e40b881f3011e167431081da855304942f682a902e2023c55883578c42296a154c31707f617b41ab89df0c4226ec360824716060e24011802105510e2616683fb13be061c3108a9f024a021c317850f0a720d7441b8389184518be73788371a110d5e09280b502e2023c1fd86211376296a05ac317010e0d5c05a8001003a008c010840d18d618844058570816b0d5c18b83fb024a18bc36c80b50bde0c2c7a786db0f5e13b418989b88f5f38e441b8cfe8db7188409287e90e62204c049835d1a4902d63108125016a313c36d8e1b006a252205ac621024a1fa43988bb1011e02d236cc621024a1b642f7830b0f5e38d453c8cfc8f5f04943f487310126348236cc7dd1cd918be1ab83fb0c5e1b642f7830b1e9e1ebc67488371b811ebe31081250fd2204c1ae8e088f2b14e40d043578bda0c5c1fd8621094226ec3608357003a008c010897d18210d5e310812506ae0c2c3ca894b0e6301043a187308f2b38dc41b8cfc8e630c3c49989cf04411b066238ddb1c0e0084185883719e90c5e18b83fb09721cc436085f1108a0cfc3d786631bb51cc602a80870052006c02587278ae23992360c621062e015404386c100020074011840d1016375a360c31707f6021c31786d90bde012c4b586c08db336d43f48ddc8d8318841fd818709723dec3d783af0cf2120c23b85010b92158c23183b48c5f38140cb8dbc866b12d450b43178bda0fec043862109420cfc4dd862f066a0e2c37f83171bb518be00e80230036012c31743358c4204941ab867909ce0cd21abc7c30db10cd6185885085532a4c6088bd9188d08fe2f8852f009a22f4151824d0e6108262f882470a5e2f0c68986c1106e1c3c73f4199841e0824108413983320084092830f04e61e443d38e951dc60b6416a82a906ae0cd411f81390f29142e76289da8333010c2758125061e1c9c285819d03322412393c30f008613ac092873d11f21c9c499485d85d205dc0a74851824a214441b8a0b061e38da428ccfd1a460c3c31c484d8d3a2502422c5f1075e19e4219824f0b4e184c28e85008cbf01441fc80870036197c41b8bfb124120de09289168cbf04946928c250a720d7432f808f00563202416c05107f217c429782991182091c126801b06560f6438183c304d22714078482587f617c430e8f7a8dff17c412786fe85d7013430f85f105d519662768313024a282c4128659006a088c72d4825824a13b41898a0b07f6209449e808f010e3424661804d1d51209601a86598be219646844823953e343240cc187024a0b341fd86211e9e39c454f853906ba2aaa0cbc4ed024a010406f893d0f4e290c0cb819d0ece1f9474b48178016290a31dc3f9126618ec04b8093199637a468a802d1d61204e499863b0126203e5728cf717b232023f4c313024a010406f87910f4e1fa4110480d87f232a43de8c48901717bc1fc81250616006c025880b09da0c4c4f6813506aa1f941b387671d3a0a040ba81d70dda306a405cc4912fa304a0cbc125008220bc0cb893c8ed717bc020876b1c451fa64e78a428fbb38640208125127a1f0e047862e8f7b012c7544531824a14e41ae8513110e1d1c3f6876d05b20c3c67f8dbf196a14c462a47b1824a37a43d88dea8f7339f44918e7e8f6b0fe440747b186ba27b23d7caa51bbd1eae36180970bda049401a84e3044616e43d384e709a61acc45289da8f33375c1c58c5e8ae3375c2b88c5e8f071b0c33485ed024a0b3411185b909ce134c7b486b313b61c4c1a083268ed700c402080351262314a3abce191bb61284020830f126613240098ef306aa0ba44d287911396084a3a6c0351896309c123852e81cf014407344d58a6e025c092835d12821dac3b689150d39032e04b8187024a) (ReplayFast.packedGroup 6 0x1e229ec71d0ea214f23f7c2bd01011fae0138b228fd3199434447dd873e09a23e5c27b04d1094613a825104211b6601e858b14a1195e33382f50db1162e01e88588747162c1d186568f8713b425e47b98bfa09123d9c2db02621d940a281b48e43136c36b471986821c621c6c341071a1c8478e47b1842a084417482350f951ebe0a4814f0b0a074a0d5c1ab00351eae33382e485270a4c124822c89f7024c08d84fa83430a7c0d047998c3617dc5d2864a8f2b1e546c18d790a6a35da3cacf5f0a7614e46f0422b863608aa3c1ca27092d1dc6310836b1ea91dae3b58e2b1b1214ec70f476b8ed614e429a8d868ed7297c6c947658ce604c426746c18d461b02160c4ab0c7a0b023b0c62104d51d6617a820e8e471c8c1564757804a2c8a0ccc28b03311d3633683230bf61ada3a3c35b14560cc2398c867035d1c9e76b89788e47158c2bd89788e3f04b40d7824187860b9a0ccc24103311c06078888b01e91aa633986a88df319b417346e38b12074a0ccc2750dc617740cc46f386ee09a2373c36b06f21312371c275051609aa36dc015001e199c17a82e30db308a417246d78cca133a071c0bd095a038c2ed46cf8bbe177422784cf09a21604360c5190e011afe3f786868d2f15e426f85628cff024422a843e86b30d640a8465586820d1c34245318f0a3cdc37144d5885e27ac306430d8a721d22154c08d044909ce7928654841b096478340cb823e083404380b7003a008c01080cb03e61c9a065c30f00820e2402580cb04f63032106c0b7061e047c020820d04e603aa106c0b7003a021c1c480210a6107d61068594820717e44a140b7823e02dc081830d0f221e9c0fa4171823e05c20fac02f0ad5040e31080b70082047c18780cb04f61cc40fa82a907f6399466086cf011a399c0818d068943162423142a9816e17d4242830f023e010406580eb1e4625e413d8ee90a5615ec260846309ce12bc21140c3838a030a0fac1f5016e0c3c08f8041010e0fec075875b1dd239944dd8e6709da05cc09a817709a60aa20fac0b7061e047c02083fb01961cc413d80eb1dd2034c18781f509423b64046878f19a2206c4dd85ef19a63dec276817b148d1286187811f010e346c2f789431ef6347468f84ed02f612f440f84d3005e12820facd19011a333a075c7910f4e19fa05bc43b08d21a5c05b843b08d102de075800f023e02dc6eb86bd090a11440038730816f375c05b80d38bde164a05bc0b701a603ac007811f010e085c1fd873103ea1afa069c21703ea33ca05bc0eb001e0c3c05a811f0082021c1fd85ef0b26135406587310d820234069852b089e02dc0138c028d8302d4166811f010e12e41fd8731011a20346bd89bb0a8e25440fc8ca68d7f0234356cea91949135626a8027184103ae21d8469042e03ac34bc4eb023e010433c830f00823b543b6867f93a2088233cc7d70fda19f21fbc66f07ed083630f820c8c83048c320465f895227e232cc095121918ee2f8871e8c7302543ac45b58cde16d2056c0110159039e2fe80e68c5f0fec4b44245809209121cdc04f0735089e30e8226867b19bc19e42a38bf60a8a316c5fb0ff9173601787ea8b3b0ff44de4571809e251a2b7c5f70f65151e2f789108a2700bc421441d8c361be21d2c66b0d7d0e3630f8800854b011c20e42398c3219fa11bc5ef0cf107ee27e82a4810b00940848047010905fe0fd817e81d7144c02a843b01d611a401a80870712013c11b848508a214ac1fd8cf101a637e43678dfa81a7049427680d311e908de0438389009e37dc0fac125006a0c3c065805507f602d404384d5050e247458f87910f1a1e3c1aa87550eb63ba41c687a506ce07d416a82bb054e0e041d283db17ea0f1c12f8d7b036e14ac26084bf0806151c11b895502be01b211bc239046e3d6a2a3c7290e4618b226ac30f024a339467a85ef137627d467b84ed02f6207440f875b1dd21db441784c10a1e0b620fcc4d50aa61d82075c43b016a021c6ba81f90712014c075854709120a8447d85eb1e4625e44d98ba904d606b4163827f016603da2a3cddf061e0fec16684b91bb2376c4dd8503065a37742768705119e28a2075c55d0b2a0df407581b68a4f149c2e645138a2614c66eb804b18850fce21883f28a27021c1c4450f8a560d540ea81b68a1714ac0db44d58ec2151c3b844a1861e01043b2876d071705cc42e82d487130fec00d4317809a006c17dc5e10bca0822154c02f0606053a147c3f91d61088e14d85f7045d0826460852f1d8e04e41dc87f083b70fec4ef41a1851e01d20a3c05112e504e62fd804d053222f441d86ac820723ec24483551e4614ac3a340cb8c4224b45b840b5824a02d406584eb008604e4186817103e6088c3d3859d1c4239e402184eb0446049408186610d86378c5b0842b10d220ac269819d0a15040e1048de6819702d4065801d00420494206840b0c82040c1fc8e770bde3d3c0a380b50196008c0108125081a102c3208e77003a040c3d886970a720d74298874700a22f144354147816a032c0108125081a102c3208e77003a040c0a3819787f22fb20a3c1db0d2d040e2b88e5a8197032c0a385f10206065c1fc8f4f0972211402885f103420d5c26a803b0e99068605a808700a217c4166882d062e37ac41b8cee832f051c05a8e5906ae00d43cc4103828e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3402d80470baa080c2e7820109ca009c09f893a80bf080402d8203008e10cc013808280b7080c0fe88a10c3e028402d83f9009e3e2c07882810bde3dec586805f00c20c3c08e8037163e08841aa879100ae001c27140618c3e0fe42f78f7b17da2e4c56f8379105d017e2f783f90c3e017c5ad8adf06f23c3c417405f96c62bcc01a83f90bde080c0ff8b3f0d6a2fb45508b770b3a02441898b6709da007c428405b80ba2fb402d405d87f6005c3c2405b8142016c01c820303fa22842ea85c70a0a01743c887a7103a0184031806700be2d6c1898b7680cf080c0fe88a107da0f7c197806680c700e4030820303fa22841f683df065e187c366806300cf19c41bc817c80c7080c0fe88a107da0f7c1978039018a07fc031835504de23ec140822116b62ddc5b7811d09de1a6416a897b12561c241c0818d013d018e1f683df065e018c5208b9680c700e4101820109de290c45788e516b6018c10f4061840607f4450861f161e2bcc0308e9505023c741378b5515ee0d5457681210c51018610181fd11420fb41ef832f08fa16d456f867106f2037c576805705ce202c580852b002a3c4477f405d840607f445083ed07be0cbc05080391e06018423e8419082e1194079801500ba16d4032c67106f20b9a02ec03907da080c0fe81ff07e20804448869300ba019403388d911ba059c12f8ef30d6a001c04d818b0e762a6a23ec3ed07be0cbc23e80df0b6a13bc41b8b768b6b2c3c579831115ed037e1bc835a80c33c0c10181fd11420fb41ef832f03fe16d423e8061083e037c08d880b02420de457b45b58072080c10088af11ca019420b40619e06080c0fe88a107da0f7c19780390b8e07fc23e841f01be018420a846501e616d400380211de511f67c988431601037e57684ef166d018601c820303fa07fc100806110e2231c468805d03163bca030c039040607f40ff806100ca3bcc43d818b1111016e050820303fa22842e383ed07be2d7c57c80410e6a0c9c5c0811d061e11f402b835506fa2c8435d8bb114862c7c3d087a705023a74078821f0b6a016c06f8ba28d772be45af830f023a1dfc35d8ad28eff025c5cf86f987f62fb235dc4e315f111f657c80a10e6a2e0408e800708fa138c3c8447d8ac2001c57c820303fa22845af873517020c3c08e83ed07be0c9c020861f17da2ec423e821f0f4e016c779456187f600641fe8819119d11f640b86ec8143080c0fe88a103fe2a0c050841f150211f41bc8f1d0262015c37c852b0aae2a243bf86bb150d11f653f81fd03fe028420f8a810406228454180410b8e0fb42ec83df064e2a1418785610a56155c544877f150e1aec07b8465092211f420c87d1165e3aca23eca7f09ce13bc23e8a948d77080c0fe88a115060a041508e9515221e4423686ba8f0b171c10181fd0bb203cc43380f08eff29fc020820303fa013c07980f108ca0a041108f331d65158653f820303fa22845418a85061e07fc050841f1502046c020805706aa0b643d08ea51d3a1584543804f1fbe03c22b0c20303fa3a5414080f101ee00542328ebd1151028653f820303fa228454180410c3e0fb41ef82011516047c050805706aa0de41be8327150a2a0418782d90eda15845448f8b150e13ac33c4561823e0b643d38ee9012e14dc3c2875d02be239a050c20303fa22845418a7f0c3e14ac00380a115be15745aa8a85151220641508015152220b475a891e814314ac545820303fa22845418a7f0c3e171c1f683e70b9e0fc41ef8a810ac23e2c543877f01420d541bc888f1509028653f8f8b150e13ac10181fd11422a0c003852b023e0104137826d0502028423280f3002a1be442e82208df329fc1838315061e2a5437c8a84814329fc020820303fa07fc1008ed31f8e2244349801d0142233453d48cf8b8e173c1fd83fd0ac1233610181ff101a02f239ac8b9168901ae39a806a91930fe400d48bf8c363be245ec84d0ffa2d02452ce95008a3a7a3a1c0450e860f4a451c20303fe009405e488b88e229ca433c2a1092121765a18e9681a30334068899c90b322e456141df8cde0ff40ef473b83fa07fc0d840dd8e760372428c12511f23bcc29587a7129e015a426c5d50b9e13940ff8201029600bc4a846278b8e189a039c5d50bb201cc21c48458b8e07f40ff85cf00320ff42af81b0908713ac2778bd6860b0144182483b848e17c411643058bfa0c1239ac7350e0d017e1878315172d016e101820100be016c438482f8b8e173c1ef882f00ad20de1878b96905f1d1c2b0409d840607fc04e41bd840607f445181bc905b080c0fe846508e203cc53e482381063ea404048198b8e07f40ff85cf036206bc1be855e90270fb41f8896490030fb41f383f107be2002070c087002a00441018201010602045a7813116822bc4127823508562cfc2198fa9061e2d1440980e0901f203c58b481389de13ac5ac866b169d203e08d8af0901b17642e78ed716a11d2608d87489017046c090812315ee0d6c580430d823e0c32400cad50f5228723fec02f06061bf23f8c3fb1d4d132608e84c88e57199c4f1428985ea0a22120c67302620ef4120471b8a563e321d2c3230e360e92233c5fb0e5508c611882bd04650fd61fa8ead0e42119a291c51f0a461332369c66d0da51d461238f988e3b0b2408b4205840a1a222c1c5190b06) (ReplayFast.packedGroup 6 0x2c820aacb0503fa080421f89a111e61f840aa800c82db14ec3a440d18b8e173c2b28b0503fa17641ef84c7092a03445748bf1167611c40eb899c81a3015c1f883df01a2099c1538f430bd103460688abf15ba14ec52b8a550c562782068c20303fa06f444f853b01a2081c598416b95be019a0abc06715be055a0acc4eb1f3d055e033816b1d9e056427e867302ad05662e385cf0ac60ed20abc16b12f2119403383df0b8e131c0ab8f8b013e2c1408d813110fa1f5c0ac8b5f082a10b454180270fe105664bc8465160a046c42d879110fa1f5c0b5806702b2230c10181fd01e2011c5828f8b0e6a1a4420a842d12ea2a520acc023011e2c1408d87390ef2019c0b58f8b00e60ed429581a502da3f1c39a41579f16027c0118b0516422c641da8979000e11940ac879105ae0c1c18a8b3702ae3f1c27381678bda1ada0abcb05040607f40ff820102ce055c0cf85b485af3e2c590820303fa088414080f1008e2d2c46b822d9172203a0accf031de6056420c416b82d6019c45c8b1682b32c1410181fd03fe08040b4815911aa067e43780a5118905ae582802300e6019c1da852b0e9221620b2c4ed1f3d038610181fd03fe257447f80a51105033645c8a9c81832c1410181fd040222340aa887280e70d5403388b90b8e173c02b81fd03fe01cc09881af0aca12641f383f104fe2dc204fcb050082010c5af40898076075c0cf407380ae171c0fe81ff0b9e158c09681ae80cf07f40ff80891f0e022458280730136001c06080cd00ce2e1408e80e116c624cc00e8023013e2a9a070cb05023a158400385c703fe0f7c10087eb1512138c3d38a4305b20b5c5e2830705d217ec33586fd029a003c261856f12990336060808900e6026c003852b019a22f440c8b050196126442687fd02ca03840118a9c82cb2c1410181fd006200d401d8389004e2a0c4508a7c81c32c1408f81ff0402003477987ed0f4e12fc43f82d6819b0224060881900e6026c0c38f71160a2e2408e8007040607f47a5802312662d9c4508ad500763bcc3d382d705d21bf40178b4e8183049c044409b83fa07fc1da81b1025e021c5dc407381120fb40fe81ff07ce0fc41ef8073000e02440d8809d025e020e0438a1c80e702240398083003a027c54e81270ffa2aca041c073019a10ec582820303fa020c7b88aa312660b6455087a711423bcc01d8a96810702241c08b05060e2ab40418b8d061e2daa041c20303fe0304041809b017a09840078812819b2c1410181ff023a2bf45514073811210ec1c083ed040607f40ff83df0402008c22a816b00e60c1c19581651196235443980a311be099413080e1019a23820b2c20303fa008c22a816b11422c14116815502b60592116c20303fa008c22a816b114210ec1c08b050b8e07fc2ec888d1216028c4ae826504c2258c070803b01a2124c0b2811902b2206427c899e82cb254c24e40e1840607f4450843b108a2c140ff8ac9023a0b643d387df09c610fc53e852b158e03840d84073840607f4044802308aa05ac450843b07022c140ff82010baa11f424e81611de61e9c16b82e900e605940ae888d1216267c0518f4312ba0984119800f1ed901ce10181fd11422c140ff82011196235443980a302da237c47882611e8629ac470822d046603340398049159a1bd44764161960a07f41008160893b2c1424e8ac90fc200ec006416b87da0f7c19385d502d62c145ad849d00823afa23ec5d5160a07f4100897711c6056c39c8b2f08fa12765cd849d087d175658281fd040216d44bb815511c516d658281fd0402059c0ab88d4893b07f40ff852b0a6a06c40978b8882d72c140fe8201023a24cc5be847d093a10fc3f0800d02c305840b588d4893b07f40ff852b0a6a06c40978b6688fb2c1408e81fd04020b644bb88e30f4e056c77943818b8e07f40ff85cf00ae27340d7427388ca3f0a0c6c7051451062e139873881130f7c1f3837f0b8e173c02b856506ce0a044bc8465000e2c1410181fd0402062c58e811b031a008c0458ac911423e2c5ad8b8111ae1d0c215842d046a0224542418d89322a8a0c5c3df07ce0dfc2e385cf00ae15941b3828112f2119431080070a56189c58283ed031a19940c5849d0b6a0c9c7b88a9b08fa2a841ae8381061e102c4fe45b58cca171c10181fd0bb2228414d82d3092d127614085c70bb20fc41ef802307020cfc3228a1f092d0e06582811d040607f4450895716d5062e582811d12f2119410181fd16763dc455b80230116062a0c6c3df07ce0dfc2e385cf00ae15944bc818d070111f65828a9b0eee2a5a1c0cf7115650636582811d07be0f9c1bf85c70b9e015c2b2836705021194003820303fa008c59a8bf701160d74570893311422dca0c5cae91142255c5be417d85362f9a04fc20303fe027a04dc0250136228a09fc2f70939028617b868880c717540ff85cf0402018c0a6409f817a026e406875e8107080c0ff86b480cf04bc2ac873a80c7139409586fc80c3016c1f883df1e3a3e9c1fc898e80bf0fe42f78ede80bb047c08d8b2880b7187c02f805d00b63dec03180611dbe19c45c9405b80b6011c02f805d0c3e019a031c05b008e017c3c2805d0c3e17542e3866f0b3a018c2f680110a0a2eaa030c05b008e017c02e861f00c2019e2ef802700c7080c100882280c3187c02f805d1ef6)) (q (ReplayFast.packedGroup 6 0x101c20b47198e321cc60108c42854701341514729893a0f1c0d740078252001a38cc70906061d42384c02118d51bf618184df0cca1a1c27e814e87cf0c541f346f58cde0ff452546db812a2e62348c6710d211b46008800f0d9f17e427c86c189a213347c488ab0b4215e47768078844f0e4411346bd84ea2fe403a45258a4a174a35dc5ef0c26265430746a7857a0fac1ee861f01810e2e08e87690f4a0e2a349c5ed135115a62f985688d230de41a0c2e506820b9a347c6910f16290a2c7c09303ae13ac2c746818b5616bc347465788e211547d1434186820d9c5b88bf500e1191601785cd0426085416180748c6f17f4599462b805e28d2313cbd103422f9a312c1b116f206d22ecc42f0845175632685450e9d050e532855b06fa050c0da45cf86fa23ea2e3c55d17c9164e00785928b6b150c26e459994ee052a2c9c1c501c516363408a308b07145c13387648aeb047c7ea44ad825a0b941af807086f719c41bd82290c9d0f2e1e584ac8ad31c4430b864a8ac30dfc1dd826a837711c404a81ba8a8b0f2426240a9877202a2009c3fd0032004c35381508a670ff41fd85078b46157a082c50715b60412003c0070e5514b61c9852986e601d228ac66509be1b2a27ec3530a523cea256c5b103d912962c084af00f10276259809c830b00940c2839f01790eb639483ad0c4a1b442cc89e6820b1294082449d87220eec03a4499824a048c6cc447f8c4216545aa855d06fa076223ec5dd1009111e256871c8887048c7cf4419811e220220ac0210046300a209c3e507b209b4134861b054d0fde3c48a4281bb11d414380dc87e710bc03c42b7872606d2082c2b702090fc62d08428876717f41d988ab0b4201e21f6c03d0dda075c79443e780820884786817487c30ddc17343df86ca1cc21c6c277051609a21c0c6690c2e22121b4c4cd0efa1342199c02f01c10c361f183490f5d0b8630e859285b710b44344141824a0254237814085af004c2f44007800e195a168c0070db5068600381a08563001c2c14267800e1b02116c0070d9d08a6003838c844f001c38c4207800e1e0a101c00707e507e600381f88403001c43541ff800e16320fec007132506f600389888347001c5ec419f800e110a0bfc00707ed05ae003847e82c7001c2a24161800e089a0afc0070c6d057600386bc82b7001c1584157800e0b820aac0071d55041e003844681c3001c11440d1800e3bc2066c0071d4103060038b828167001c5f040a9800e2db2053c007135502960038bea8147001c2b44071800e01c2050c00706d1027e00383e080f3001c03c4075800e01d204ec0b312cd026e04a846f007e3f14168409989d215d2041c00d0fae104a039cef30f4e290a031c4f9149101862368fe680bb14d421f4007800e17642e78f7108c5016e09387b480af19cc26f80a0800f001c00e8023155a080c0ff80bc800f015c0318725160a171c2ec83b512f2016c29580070aae119402e8ad5157e02d40438ac90ce20de40308f1d05ce125c566828105360c1c2758ed315890176582805d07da0f9c1f883df007601cc0068a1b0fae020c3fd8b2081070f7c1f383ed07e2286c0438b0500c22c740658b19104a2132039c7490572022a031c20303fe027c031807300c6015c1f681fd03fe0f9c1f883df0132107c04e8082813307f40ff809880c7015c0fe81ff00c6049c04cc41f1031018e04f8b0500c604741168b1c80c7027c02b805b164a115404d809900c609c45f180c1162d018e582805700b62afc01d8455014a028c0ae8b17117200bc2848b1d00c60ba43fc409b800e024404d8b24814b029c07040a383fe080446582030402237c0518872813f027c02b80a517c5029e10181fd03fe029c48580a31119029e10181fd03fe02a40538878814b2ef402d8099160a046c1f383f108aa0294138827f01831ff4346812b010e200454540a58a122d4204fcb51040607fc35a8aac80cf00a4083405780ae019c7b880cc80e73d9454d405782ae05ac02b8091011e2c9202bc16b165a055c0b5806700e6015c10181fd1142171c2e7856500462c1408d80a50182027c06881550cee2f6a0aac53b02a903462e385cf0aca2c14100804116ce1dac298816311e5027e10181fd11422c141f683df026219cc26880d10082027c0b08b7d09f214ec1978a0e81a3008c0aa853b17d10306033807302ae05ac2e385cf0aca015c10181fd11420294582802317922d8c02080d101822ee2068cb05023607f410085391f3e26840af88f2814b2c1408d80230406080422a8bc916c6010439c877901822ee429c8f9f03460694052815f10ed015e2e385cf0aca008c02b8455164a2b4406880c19f1a2f0a02bc5c70b9e15940118b0507da0f9c1f883df00ae01740608b2516762afc50d853500760552060c20101a22b4457480c10a7623ca068cb0501a22ee40b68bda81a32c143a4830d0a6e2f22060cb0515a22b5429881630ced015e2e385cf0aca008c582820303fa0804098867309a21d9427384d300ae29d45e48b2515a2046c0eb8749107e282c46a888d0a6614b43e68333081e14540bf40578b8e173c2b281310ce6134427383fd00ae008c58281fd0402034430d8be901822afc29d89a111e6056c0aa40c18046026458283e7040205b40cf85d501820b6c07e87af004e2a020cfc5b71e5e) (ReplayFast.packedGroup 6 0x52e0e2814a82ef07e453485270ee905d62a98202829705442ff814a82e7031c25c83e9090a17d430c84230cbe0784226857b08c5031e24280c71e450576173839105c5031e2ea88a1090a17d430c83fb089a15ec0638a6909ca26ec28885450bd2108c33d8609042637b2088c4850bea18642a981f9040620fa063c4850c3211342bd80c7022a170c08881bd08c504562428619089a15ec2ea83e91002158c55781f10dc904462ea8dec818f121430c844d0af6175406385c308c606f46f640c78c3212140cf85d5018e38a206ac5e90c2619d412f83490d15031e06385d51abd031e2428619089a080c1f4857b0baa158c4008d170baa086c725875b0bea121421184e702ba012c01885d50b7a228408e830f02e605d40bb80c71de6138c01187751815031e2fa8485084605740258619089a175440080d5018e045423181110ba212c445686ab0a0104560ae804b0c3212140cf8801047207e42dd84f5022a0cb4456421b82ba00c42428619089a17542de88010f221e9c725811d061e0b6416a835505d22dc41b382bb050207c410d83df035e08d405c8f9904fd15161f484850bea1864326874f0d1215121e2c54b078917562428619089a12142fa85d5084607842a582028bab0fa424285f50c3213e427b84f303c2203c25885d48dcb154c2bd83e90b7a121430c83fb1efe2abc1bb8545035e1d3c0e284b108c50fa62de83e88d330c543768a030d3116f600a815c87d3121430c83e9089911264428c9887d312142ca85f5089216f42ff88a11146052c1f48485140217d45b886e5067d22be0108c408bff0d2c2ff4449914211244518151073e0e545b848a38bea1214534861907f6228a224c8a1090a17d430c83fb089229a4451c1610d46256427248a1801e0572224c4850b2a18640a781510a4e058c0e989b10b121122423c43100f11a2624285a303c10bbe1e083b907ba0f647a941858212061206ec08d01fa0372068c66700a20344423831b063e01d417782e5072e1a2237dc2f70f551a1633186fb0d09227e18880ea9123212c41c478189d21e02146cdc51aee378405a8d3280e30a3414e8071093a09b23a6c097012a31d2086c075020e011c086870085170a2c1b08074876701441d944c389861d344418284911b0254779488988de02545314885807a31da26dc4f709b601e2441c3231efe005c2b745ad916216b47c4488188de00221f3c1d707cd21fe274867890fb0a1c48e8f2710a121ee0eb84eb02e921e62ae81b68113046c0444877804a0e22061c02b018521ce1fc8f8090e30d3c79e459384fa104a259c3a11425044625981108a37146c27f42c987ba0b2204ec18f1d9e122447d82a113b22f9c04e80f68a0f164c50843ab875606bc0db857f0a0d21be01c8045187121b618889190c5121ae3068ec708ca0d543474867810e234a42ec30f062636fa164c2c90e012146049803b15c5213e4288041109d21464288cdd006e305a428c03d0a3f00ec42842a58a3e0a9242cc34f1e1521460198c2a909f00ec01a8c1a81f703ec06d484d802a04243d68845877a03c2263cbfd098d18363108f2313ba276476342cb85961832421c56104d90f1629f807884971b0c34986b3078a092a355c5f908461aac7ce483f89ea108a369c5f900a208c6369832304620b9a394c9a50566041a1d9c5791dda0eca1d6c3dd0e510e161c283ac8113024c04446bf89c21afa415c11d12ad0aa601e82a881d3156c0744477825e11da1f6c09307d91af613c86bc81bb011406e41ab809e06aa38fc11b141519de08f882a8b73048c33b438f824616e20dfc38f037d04ce04b8132876701441d9410187f604021b6c36d0e3d18e601e8638906f01044c5451980561462349c6610d25208e2f888a68f7300a43dc43e1825a0f82199c30306651e661458798852717c4149425180520942141c02d0505091601482448f9b17dc41140a9868602a2368c48d0f99148633586d0894b1484252482f8be22aa22d8c5b1123515c62fc85708b77186c2dd482d83f62dd22b5c11d0ad50b3e09282ce8ebb04843ae4683823a24ca1cec6c30cc21a0c1ce89e48b531acc2d486ae8f3b012c01483888b571adc357879d0f0616ac28e8078904700542b7829b02fa186c11788a7015209ba40cc015002208022bbc5a70b52194a278c47508de39d2254c4a90c2106fe2788577037d205e2958eae9027155403c46b98626047435c410590da0414427480f8af6167c03c45658bf213e421141678ce6059a282c59f0a0a17242b244ad86ee2abc256826c901b048c29b8826863b0c9418e807485df0bbc178807487db0a1c1f641f783ee290a0b2c11f02c9202e2fc862107f63d9a402c4b1142d2006027815c8ffb19ac26847f38c42068a3f5c039085a11b453147d186063b423e6c04f14491eb602381090e011e2e16380ce8a33071405d44778ab22c6c22585e3090611dc26784d10c4a14642c280788f130c4410f458784da1bac2c387ac8f0b03cc3f980f4828713a477f40e987fa050c1be8b55003606dc07483c716fd1dfe3bf82e28f07170c2e884fe8b4b003c2d085a501f1101608f84048eff08c41ad477d8d661abc1df8a4e846308c41198f0909391dde2ef86868ed311ec226475f8b562de225ec4e909791d0e17b8f148e770bdc36946418816103432047359d4a))) (q (q (ReplayFast.packedGroup 6 0x15561be8b550f0e20442aa81f080bf017c6a94763801a1f84539474f88e23e8a386c46d09b91be676a876d10d91bae238887c8b3713bc18a859a8d8f11c41f646ab8bde16721e7c66f079d18be5a188368b4f169c43945c78342242403a4557809610cc2f787be88b317b479f4419824614dc3db41b387f21ef2032c67100c905fe32b8f33159d058e04b809312710326064886702c103260648dec818f18bc33780c703b605fc0b140ef8bde18ba075c0cb1a6d032620c80eb0e4a16542ae80c906fa2d541f780ef017206ca064c2170e4a11642ae85950c3a0acc1be8b5501921e6c5f78647054d12ce39285c701720fba23fc125023e34ba20cc19d01d50f266c7849681d703ac6bd42b5861e13ac769419d8aba0df45aa83ef096611fc1e486ea81d70ad435580eb033a106405a87c888330fec04380d681d7067420c86ab0c3a0114091870d061e13ac2ab80ea833b187420c86ab033a1be46fd4419856a1aac20c861d01a5106605a8d30856b1064355874f0c3a1b1c15a474f816a336a15ac1210c3a0ad437c8d3c8d8f0484363470d8046321237dc02319511b1e02284498cfa227a20cc6ab010e02d420c801d00420e242248c28883310640498cf08833106404386c7006200dc01e8877183110663558087016a106400e841508920e22372cced016e33ca36acc9d016e3292224c04b1a61106610b841918ee112404986c68833061c20c86c7007a33c2363c6ab02420cf4363866913591b1e30e83fb14661b1a33ecee91e0613a433e46c786123772355cdc910ce1a4234acdcf137637322abc6790eb63ba43b68900833b048c022833d024601142ab84e90622227c3b682d91dd20674260465182521cba15ac04509d6075c15a455789d220e226bc4e90885076e2fc81da88a300dc60e4421812600f419e410d821a041c1dfc37313490cf6779889e82c7155c30e8163067a113c2e083be82ff177c2ab84d70c3a114443a8421090605fa26bc4f309ad0efe32883d9077e1a52354c12b02c11a9602588768d170a845f343978262015c7c686fb072e3ab2344c2871f81197e7c6865f0a2919ee1c3865f0ec919d630d829b0ade229c5a3832a869b174c47b834d05c5197e273881682cb13b42304035806a0592280c4eb0281119e29a8fc285230134148883c874b3f0c2808f9e8583093c4178433075e0b04308435b823e14d40dd428b80760592124c13106460e94441835b0c0a0dac36380750516092423344dd9f8e22ec7e144db8b5a192a1e7c54109b9034602883cf146e0e9c098839b09b60342324c31300761fe2125c6711532109a0b5c079085e05aa0acc04302b108a627c866b04960054352406584520192302c66d0efa0b9a2ffc40d0135092e27c824b03251756015828e8b7b0bf44f24427884e01922c0c3070999020e01f80828adb047c3e1456388da00222a2cebf0cfd14f6497878c884f109c00c898e884f19c4114c37904520b920b5c04f02d6109a293c03d11190e2e1c587d28a23134c1c5433185d20cc436a42318cda08c2280c4650ef513d6274870c89cb0c443fc8ef305d21e4410982350f110cc626989e4850b00bc179833082cf145c1c3835b02ce168c142871114e1130e19184c306b513360228ea51d3a20247b0821e896308d43154225807a08920b5c16b08491216339877e86631aa4070833088ef19ac089444b85f22f3a207c44f10ea261a1f4c7c11f3d079e7b5807481e7079c079416b89e605aa041c09508de020a1d9c3a11d5a0ed21d4c3e5054d0b761cb82dc845b1564116844a873719cc0988172863315ec2c084ca857719cc098834083ef1c140fb4239850e2bfa0afc42f078a01e4225815f0c9204bc10d40d5825e0352116c48708ed086e3c2811714c20f7451c42038ada14f20fcc76d148505de1d485aa82e717f426683b309a104562f788ab108e109a089c5fb032613e41d984cc822313ac32c40d58ab208b205bc173114216f41c4804b090a3c8c0ff80c7016e045406a8023004207e40de8c070196301206ac3fb0c320fa406384851e4602dc08a85f512f2080c21184e70af612e42b1811302e6047c29588a10b7a0e24025803103fe3e7c0bb80d5090a3c8c4bc81ff0c3220041fd89bb022233f40468cb282ef031c2428f23016e05cc1fd8619022a032c0bb89bb1c9d05de1fd861907d2031c2428f23016e04542fa89790406108c2bd84b9022622842de8389009607fc06ac5450a021444258865d0a3a035423140b7818e05cc2428f2312f215ec45085bd0712012c0ff85c30aa6118c0de817703f2372405a80b71ae107e60108c39019630ea0bbc5f5090a3c8c4bc857b0c32170c23181bd07f605d65228df882e7121479180c702e6048c0ba85531a5505d60638173024a121479181151a9905ce2428f2312f217d40bb81f909ce108c0ba817283f322842de8389009605dc0f084851e4614ac4bc857b0062031c25c85f50c3220041fd8f9f03f202340478ce119b2154c10189bb0632108a0fcc4851e4625e42bd861907f6323c4dd8463096215120f0c02300422ffa06ac1bd01a905de45085bd0bea121430c817707d21864242897902263c8c295857b08a622842de83890096031c25c85f50ac61d8c2d184230ca61d3c0de842b0c0a1f246b181e109a61a2c1cd82fd0341078625f87e3081d) (ReplayFast.packedGroup 6 0x1c220d9c0210046304a0b4c0210e32315a055c02100461c64602405f8082017c25c83f90f92008c02588ef12d6321202fc04109b602ac02f8dcb1ba2373c23882870a7a1bb202fc4b900be380c37580210046256c62581b31955017e02f804b0e6102ae02080ab07f203440118643193502ae26d804107f2034402f8dc10e32008c0558caa80bf00740018a3d1af6075c1ae853b00be1cfc18984711c010346028804b134d02ae095896a80bf075c1ae853b0eb9010602f8cdf02d20a1402f8041023a3412020c05f1a0a034402f816901560244187804118fa044e016827b0f6102ae055805f1a3502ae06881690156017c68240ab896216ca02fc0ab032e05a4142805f1aca08a40688113023a3942089c03d111a1e44744891d0a19017e11480ab01a20fcc089805f1a9a04845298d2a80bf19bc01e8411111a1e446a6880700bd044e11480ab01a20ae408e8a5302250ae618a8095007a223425787a710560ae452143f39ac6034418a822907e6047472743f3812a11da114c47d015702ac1428168815702ac11483f2815702ac6a684d5015603446b38d61096a359226ac4d507e7358c055c3f3015608a472743f3815603440b48521012a16cc11a821305d21322055c3f302d2034405584e51c9a00f41438543096208722a1c7910fbe1c6c36d450d895e0c5472844e587e6393c055c0d102d200f404a811d0e721d1444687910d060d5418782251d1213943768029005a0a041348c69199e09c40554477844a3a1a1f9c4770bea186c1f98e4e895b0be47cc447781a2186c04a800a82d31aac0b4413b826219cc2a7813a82d337e41cb8168845312b4114416982d237e411484ad02d3143467580d10a1a136c04a8dcf1ba2372c6978705062a11c41438699044a05a423b431b87f20c6a294c09118ed143667884db01a2025469b830f023a08946fb44db9bf2135630d8a36896b11c4143853d100d12be04a82251c9912b633583f91e41002e341800b1055108e2e485c109e6045218cc31908b612bc2538422892b186c0f3448d86ee12343a3824107dd12360ab84858ce60ddc1f082ef0e8d044e6cb811b1a990346068828502250c1601786fc822703440dd81131a8606ec08e8e0e822703441428e0f01a2044c0ddc051005e08020b6c051060a17bc123822f078218ec195834705361aea089c5ef0b3a350c7198cfb022605b46c5411392c233ec446881d012a0b3409781131c620c4c7178665146e186c71681bb067605ea068c6ab01a111f62f7842e884304842104477807a1d0203fc07f10e11166330899a81cb049c07243b3824e1552114c5ed04510e0e20185fe849317c412442c987060eca15ec2bd0591056608f8158875b0f6c1d6430d869e0c32158c5bf0561092e30f824a886f04a436943f18b3e0fc2071c00f01c510c633586ce818f12e406342c18be20b02118c5fb046110be1fe8970885302443a644258c42160a1f9c3fd0c050fbe093881087bf04a43a143a78c3e161a1cdc0210fd507de0fb8dc086c704ac3da41f78bde034402783631af601dc0fb84f90cd604ac36041f786ba14ec6968dbb03ee36fa1b1c5ef009e04bc71782738cca0f7c360816b89e605aa03bc61b00ed071e29d8fc2822713e411b884f025e1ff4295854f0226071c1398564822710bc218843481a303440898db8838f383c08e8d428227071c0898d7a849b01442f7829b0dba15bc30484da82270d8c089824d19d6336c67c8cf719e60d7429d81f6822719ac089424d86c637f4126816d1a6d0d8e02885ef0f9a11dc33a41138256044a126c53b1a9a046c0dd8e4c82db0d740b641c7874e04bc23b839b02e613dc0e3842f06c6299c12684651f1a14ac67880951a6e00ec7e1811d1b910e6e0978477074e01442f78665049a13541fe812f0036071c27b854f085216bc7cb84ca86c701442f784d4863717d479541e787c212b41e08aae81a303446dc413b86ee193c1f081450faa06ba068c43b0bde04c4028839b090a139c18380d11af633c438f8d3681a304c423b80510bde12142d680d10bde04c40288485063e0e6c27b83a708ee19cc256831b07e6079a068c5ef0262014424283a708ee0e6c33980d1049a04ea0f3ca67092a12ac0f3847c863704c42a183ef0ec90ac62be82b10ec904ee09d841b063618f4492431b883617f418d863305a50c6e23e864a827701442fe8425027618241698635045d04ee02885fd027616420f3c31f06363b940f382f106c5071e09780790a86071a126c5d311ee093431b43df825e0f7a0e3c1c70c4910d603c812f0a86132c1f7c5850c490f7e2a187208157115405541ab812e048c3b140778bea0fe40d5848d0da20a8402789b301ea09ac25a8077015e259a1d0c12b0e5d03a609780e88477047c11d423d86fa35ea072cb5506fa23ec1f7861f0e5e039411e85e7020e11641ef83a10b621ba211ec3ef16aa0df430f872f0bce0394083807107420e7c11e854900250396013804704ba06042868081086e10d407281af036e071c409450d804e09743504459853a1b0c067825d013e1a1408340cf88b20cd4067416b8bde13dc0b5450b804e07142a844738cba09fa1a6c34d059511ae3318a3284b7096c3c542b3856614a4394420388d611cc2868202883f07142ad8a49083e1d7c3c341d583aa142a074c0e91491)) (q (ReplayFast.packedGroup 6 0x18e3d1883500c635820b4c16d008203bc2f7804f07f205a40b781f71a8105be14c88c1114e0bbc195416d8082013c1fc80db1bf21994020851509be3e34273816b0afa1ae2016c02d137d05a600e8b06828f051c2ee804f053214bc46087b9114e0cac38183c30f9603e422380f082bf04ac18240ef8082013c21185ef090e034c0c88981075e178c27b815e81b704ac76540638e0a2d9202fc12f0082013c139404180be0a1403180410c4228dc68d408b8e0a0fda031c063008218840458a371b51022e020862100be1564116812f076e21d40d1848300f3128431240638082202c02f8041016e03bc0c3816d01fe09ec03180791a9a35941ae8121016e022c6468d4500461082045c19f1a8501e60458e51016e39347078079004632ea045c11b0076024c05b835d01b638c4187896f145e1a0a031c16d065a03bc02080b7011639546b580631d2103fe310876116e20eec1d4856081b7188411b80210046068c2cb8c0c811705b419680ef0116353c72b8e1100f200841b18c5c811703bc090808b1c7235bc18785d700420d8c639408b824203bc020862100be018c6a5803d08420c4424580231921018e09080ef0082188402f803b0626018c210848b037611da031c31303ae00ec0908093030e03bc0208621016e017c5bd81b9050205a404580630c921ce4383846506aa3c943b38f2312f22dc475b80db02de152c0f58805059232dc19b84c7130625fc07f8385130905a6077804100be05a40ddc12b0f3906e63b0836704f60d5465b802300c5067e01e823881df03bc020416d80be05b4290805f00a208020c9c8591e75038e1bc8a6e8083010468880e300820c6c3328e7681c7038c0208d5a81c7017c14280411c8a010402f859701c639d4187811d007a2474089879101aa162c66440e380be06ec0208e2081ab00840118c0880f3024c03c4073804632aa02fc07300be19cc044c5ef067d01e608d83150449017e02f80b700e5017e03c8ceb00be01e4697405f80f2372c03c805f0022003c0c981611ba2038c6d98089018e35ca044c0d50111031e2fe800f003a031c052419380f201046e2407980f2064c67940798326017c2908011001e00747008d39008237940b08e03046e35f42ac822d01aa188403c80a48113156411680890bc6067c03cc875090601e20c9ccf100be34dc008807302c2064c0f88dfc832701cc2908dfb003a00440b08dfd046e064c6b8862101aa36f433282d6832717f40b9c33f01a319946fc40798c4a1624103807909e6132a044c22d0ab205cc16984cf09ee11142528a6680bf03446e580d119d60344044807300be37446d98d2f0256038e14380e31ae615640c98dcf0e0a1a646e684e70cca1342071c11b1016373c18a83ed0bae11941d7813281a30224039805f01a2380c6dd8d39025610443728621061e047401e83891016012c70084b1046e227c194858b1afa1b542ac822d076e02e4241862481a333c402081b901a2038c08c812f1a6e0a1c01e830f08d22c7c1ae82a881c70a1c0f882bf1a4e035407142bf807a04841ae8b1f0622202c69e41f1850e00f4020811d061e11a458f835506ba0aa42ac83b7036e120c0f8826e855328dc6bf40d182560344696880b1b7e08dc6b880d5067e19946de4237823a024c1ae806281a3008c4d380d110ee32620dccdc1025634fc08e891d061e1e3c3d281b91b0615641c48193009638246258a4300420d5415481b5038a32aa0dcc91d0f22047401e809310b6138c65586a5189504561ae868281f7149430740e3867e199469d408980e604ac04440c7857e028a044c051071101ce0208de280c700ec039405f81de010402f84af1a6603a46bd8163008222cc677803b02363bcc3c88dc51b6e24746f2405f8256031c02083f319de017c2fc84f90862064c03180310a5634cc6bd87490112024c08d81d706aa06e439c8f25134a0c6414080fb0179017e02080c719de107c1f980c71af6010402f8d3307ce139c454852b011206e42a0854d046e17bc08a83190bb6038c2ec43e782361c7c1f38e250626382a21ac71f0f8a022a1f9c041018e0fe401087bd187d0f9e6f28de91a660a1c1f3405f87f23d12020c43500be04c402083f30f6a1052246c1d70a7618e21f9c3f300be19cc18d43f387e610d6142805e87e7136c26a805f026201041f989a7091a064c21a852b1af61f2425b84b0891b010402f84d509b60fcc272848d1af513964d387c909621b1c4e04397827e0e5a26dc4d50e32010226ac05f009604c41fc896a896f075c31c44b18042311223ec12b0861017e02f859708f912be33785fd15e911f602f804b02560fe475480410453008c651405f80be01040108c1e80bf12bc114805f008211f401180210506301a23ec283004600840f082b901561bac23e8c0e895f03a402f42298e62010202fc05f09f208dc0208229095d10d6095866b09f21b2c26c81930082007421d83f9038a153c21a84b10a0e02f425b8564896313e409585f9063112be020805f09f2008428a8c468267008461d405f8266165c099805f02560c1468d4133895e012c02f8041003a001451e8d7b096233a46758cf919ee0d74314840b0f4e1f7c09944b1858212be02f804107e7008460c405f80be165c1f944778042008c60a43f380be08a402042b980463002114c12b060a) (ReplayFast.packedGroup 6 0x36e4621851509be0c3c40a84e7071508960bd808b07fa01343978643060a078e6fc8ca30122197a0bdcdc901160ff439781e31bc637e443783fd0c4237f469b8db9137604740bd8dfa8413048442d417b861e05ea0f9c4570ed1078e2458de2833b197c6fc41718b6e0cec7e1412f825e15641db8b1b10ea125c2df8681015f06c40e28462811737dc16b8ded011602bc091811f1af60ddc0bc8d3a815f022c03280af011608240b88795033a1d4c69b419d88da0eac6998de70c5a13ac6db84c10bda1b0c1f987e482e319b40f38dfd1a6e101423440af8116188434880af007e11d44ba81710246047c6938d3d1a7e2abc274828108bd05c63488475007e18840ce81e31b0234f4049817083c711d401f862109d219e4420840d109635ea0cec1e7155e199c1408e0509d2117c70340af99e2022c0ce8975023e048c05786910c4207cc693419d811625d404580af03c611943488225033a382469e82b11b0106760e786910c420fec274884109a606743338a4506820dac17b83df0eee0d1c19742258c4207ce0f981e683c7022c05786910c423c8c29581e303e7199c0ce41e38d220fec1a0835503e619dc21686511896078c62441f39a7e078c69e419d9a76381470383191b7902be3108771009a0ec414c860d0ec22abc5d4870108f60b140578117045601d2045c08b1bd9066e143809508ea0c440fb82250802200a045c08b033606746e48cf1007e04940f98d36845b00341ff88b483e713ac05a81f307760ecc6bd419d87f603240ce822d19d636cc6b9847501260b542ba8d2e85ab00745918132845b06741d2822d016a35ea116c22d01920fec3878db8845b06741ae8cf1007e35ec049822d1a7a13a41f3422d81920e3c1f68dbe83373724045819b075633c41168407081627cc6f1422d824a00fc6f18095013600341ff87f683bb0e0c44a419b9a6e032c31083fb0336077424d419b8c4204946fd843d1bf906361da8f2310ea0f22045c08b1bd903961168df2811737240c68d3709d602d46bd808b0c3e0df45aa8ec70502039423682b51b7103965aa82810c3e0df47638db7061e229421680e5187d022e0c68d37016a35ec045819b080a37f20cdc4eb024a379c2f686c3033636dc18784cd0f421f9419882d483370a6418b823f08920e742d285790abd022e2758313088a013414c819b08ca11b44ee8deb03ca022c411832a890709dc1354431949e1aba1d4c6f90fae1fb44f78403097908266fe8dfb0ac6378a0c6c3fb0c4210c40c68695023e010c310867d041203241758db2841320741048482831b10c431083fb0196063409c849a831b10c405a86210822140c0c6819d075221ac6c0418d823e1884104818c8863372431083fb091610c4250c9bb1a75126e4dd8dbc891718841044319823e010c18a867d103a0c62241cdd11b660c5418c447d8cce079a21ec4eb008610f21d3c3a70cc60aba23bc9bb1bcd0636166832d10ba010c31084eb0cf23b543b682d906aa0d9c140829d0442126c6df818d1b810dfe509827f06ce0f741bf4449853208fc1b287dd036907760ee8df883ab18841ec83e5054e2ea20c5c08d0315066e08e87530ffe1a3c0cd835503aa35ea1d5c46d08ea33ba0eac11d0ea607543ff4313859a0cb422284eb023a022c6f58dc108da1d4c2cd850f0d1d022e18984110a061c140458a2906aa0eaa222ce09080a37a221ec9130cfa20720bdc4ef02f61be440f42098be208221ddc3bb087a14a467743bb87763f1c2368cee833b12cc0ce4433808a10ca218cd35039e10c221ec5b7011a327a219c1250c421122218c1250c4234f42248d2c85af021c6f6408b89de022a155c80705560b5a1f4ce9308020fa2211c4551945108675784ef1a75107e08d811d1ae5106e3b28bc10a2d099e13384d087ef0e5c6f343f38b0218121f6c8251c090fa63ec843c87cf103442043bb807e11d47e3438f801a1f5c2748829080620ca0b5c16b071d0ebe21c82ca8753349c6b980cb1ae10e9609181251ae50e1623f83639b8e047469a435d88ea33c21abc42d18850d3629b8110866f00fc0218cda865300fc0228ce8807300fc01c8c188317007c0c5431989d205ea182c039008630a216bc4750d11073e02281ce85932f5425e42b9811e0ae215fc6730262148c26c82ed0b190ae629c84d6856314e43a942a988ea1d2a146c15b00ea09dc3b04273812a00cc11cc3e91f8508de30f846b1bf108b64dd8df084370d941344207824a0c4c276803b0e7a144441941f7900e3ccc3a7419f8046151202dc05b033d07c608389a4833f067c2cb8d7a83d714d41d241cd812a024463d41bb807a1b6450a87f8837311ac6f3419f8b2e067c0c380410519039e2bd857f0aa10216219824f010a039a0cfc5570b2e06460208dec82db00f4320835682d710242dc41698eda3b5451d8788828f008c7548c9a81df008c64c405f80420ae2020c041009e11f41fc805f0ce617bc0208077009e04c4360816b0b960ac427b84231d52015c2da86510436106c1a64063839a06d202fc04100be0fe4031405f80be372206dc04f0bfa05ba02fc05f07f20104031c04f01b5017e6fd8041009e0fe406d814702da010403b80ef0bde34ec699859d00be34fc6bd812106ba018c314414782da01040b481471a8505a602085ef009e0fe42ce864302d1)))) (q (q (q (ReplayFast.packedGroup 6 0xc14d836706aa02a4024817d083a18641fd85f7016a13ac0d380fd137635fc1b881cf174a1e64161829303821a7c18384650c2a0b642158b5d0f4103f60018d8118920dc416d80fd1c0a134c03a82fd165609fa0d3c1f910fd02b601f81a68143027c00180a11bda02b40cec719013e077c00140ad813e000c0f1809f03e6027c0568003082206746fc41f38006077c00181f312b2005c05441f3807e251470287d709ea311a0f6cc4b187e140461441e3972a35ea0efc0490151070630d841d03be05f40e08ba504fd077e2fb861b053610742dd826f06e2073e18e873700e905c62378095007e05c20d8c81518cd06b621886b2834f02542378466833b0a6c2fb861f0e2215a41ea84ab092615dc349419b8c4200fc09184e91121064e1fd85f71e3d05ce01f887a813f375c04f8dc880c301846f2409f8082027c02883f9026e3aa204fc2c10082027c0928362813f05cc02885fd013e064429a8415188609cc678409f9bc6310c678809f194505ce0b98cf91956312c0c981ff1c05064e0208df5024a023400f8033001a1f8404f86571bd501867018cf300c231120a8c4fd02a23cea054c61b0536088c2b7817d015209ba0c5c66504ce1b5a05cc3b5017206c207ec3eb06560a4a04fc03300a217f404f40a389da244a035c033011a01aa04fc0a3013e0292035c0fd00d505ce11b8dd681b705bc0428df909be036a0b7c085025602141fe804d1d5217c4026816e82a3174416540a18bee10ba031c5490142018a042c2eb0109051e09181251b29046600c87da815b20946fc4085810a06440fd8117010b021c05681190bfa175404288c10a5e0bbc0a3414d9bd6382465584550a6213b469f411983f604620a3c299009a1c04223871d028e277208cc08b1bad02b608c80ac822f022c6ea40ad822e0a3c05685710bfa1ed42ea829902e60c2c0268449047e151c2af81ad034e064c2bc82690732053208bc11705f61cba08bc2fb11d2045c02682fb14220a642f8818a802705442bc801281631bbc05840bd8af602f20c5c04d04661c2c1e18173809a03e40788447045d036e151804d02e6128c1ce8074815b013414c85fd114e29ac06d832b06e202b2060c5f102320a6402688c10a5e229c18f82bd018201d42f1836105ca0e641344117827218842fd852f053207ec026823f02e6093c22489910b4a045c2af40818212009404041738be20a4207dc0fb0c21045e2e586ef022e03d20b3ca5d0441058630f867105a5031e0638388825b0ddc09683410bbe0c2a08cc2990232178c55741478b8607b2056c2991322013476380ad071a17740f288a700e904ee0278621090e1cb41f8872281a717e455840b18b42157a04fc28108ca062a03ec62101a5018629a8272807315fc2af40038006022c01c83971bfd000e0458039026201940a3843b0162027c0018001011600e409d81611af605cc030807d0fb2139c74e865f0336059c1838dbd1db233c20cdc08b013e000c0a38001016200e409d81611af605cc32f807d033634ec2468cf0833734b42778dbe82e711b40018cf91b82077c69f41618006000433d867302c104ee00180010cf604c41fe8173027635ec29d807d09ce145c261865f03361d5c21086fa83371f2427789c08277007409883fd06ee2c8c20a813b0f0d05ce03987570c0d051e0458039026201940a340b1813e000c000808b033a022c1fe80390262007475386730162188421282bb0a7e079c1b58361082a07cc1e282bf051902c60108c3e813f022c01c813100ca022c0a3809f01620cdc0ce416187c2193c09d87b281630254678409f828e11b4045803902620ff46fe809f1af601843ec87e11d4a02c440a872f185102c6021869c813f10ec0588df90072022c33983e106420ddc1af809f0c9d02c601c808b0ce604640f385dd06ee0d7c09883fd08221d1c24283d907ba090414e836d01ae097c0fe83d10162153c07b8491112e12a20a3c0390116051c1fb409f85e2041c379809f019d051e01c8975011600e40b98dfb05760d54212852b1bfa1c147f88831093e36e44f88d3682330a640f383e10c9e1bcc2ee831f013e14ba01ccdf7011604ac045803902c204640748d7b012e11b41fe81cf0336051c0998db3008e33ac69781df850e0aa41f488508337022c01c816101d235ec08c81cf03be066c67886eb1b71066e0ef80050c3e0ff466d8d4303360c2469e41df804200740f141cf82320ff438c804912d608a208cc0e91af6025c236866f0c3e077c08c8a990be2073c1168a6283bf03a46bd80970556077c6d980450e1a107c69742ab81d235ec04b846d07fa048426e803f008a0aac674872f10dd0aae23680e91af6025c09084dd007e0bac678416190ce00e404581611bc500e604580390556000c000819c8557022c09582aa8457007438c804912d60e2445941e387fa3a9c6214039811604ac01c417b894234f201cc08b02f60aac01c8ceb007e025432f8dcc80730aac0bd808b03c600e41948cf1012a067201cc46d07fa1d5c01c8cf1012a08ac08e8d3683c733c401f81e2855737240b98dfd02f6378c04583fd0c4237e46788db913760aac6fd41738be2378c0b9808a85630ff43018df884570d5c531412f8c4204ba0bdc17b1b910896048839a82f705ec236808b07fa0894397886f03c600ac4378df91a6e) (ReplayFast.packedGroup 6 0x4e00c8012803f007c0354081808e0202052c02501cd027e06d8032813705bc01940998876016a044c257095902160208136807f02140194005800a33c201ac1250df1003e320816a800b00140288dec800b00cc6dc803f1bae08dc0288df9001e00d400280891bc60a1c01e8099013637e400280d31bc5026e0758d2f1b9e13b418a8166813337440658d3e811337946e580cb1a7100160288df9001e00d421d809500b6022400284b10c0e11c420688948113025401e8089050e11c404c847f08cd026604a8dd1105634fa044c095007a380c6e58535024a01ce39c800d165e1fb421f84091f1d00d601a8667025205e41ef8377060e0224039809b1db21e447748d7b081a221a044c0891bca35ec09185d6806b10ec094817907be0d541bb83071af61e5404c803501370fe4258802300961ab204cced91e66222a039c3f90c0e1ef403940358246025401e85270e7206ac3c8877901b20882007c61b1bf21e7c00780b71bc5003e30d80b707f237e401e809900b6003c00281330c0e1f2401a8195138100d637c87ed01f9003e30d83f9137600f400785270f4e1e4404c8dc910da37ea007c099074a026405b805b012a186c1fc803d137611fc29387910f4e003c29a8dd110da3822007c00d0fda049c2fa8fc3097e08e401a846509a6003c0a540998cce0c6a01ac00d0fc202dc21f867f013e321401a8ca8810704a4032403f80a200fc6f6404987f61864024405993e6102c04d40498bd6291201fc03f006636e201fcdf900a2012404180a500b200fc0918d7b06f6372201fc03f1b9e0de40bc403f812a11bc01f84e90132102c7e34059824a0254237803f00b23f0c205840713e5016629b8d7b16aa0a0402c8dfa814b000c0288df90092020c06887110cb2139c34940838106031c05286670006186c07281e7024635ea072c0030c3611bc21d803f020222040a18dd108fa1e52063c0830006186c06381231af602e46e440c78006186c330843b018e37440f38795022234fa041c12501ca020c080c0c71c11020e001861b024a00fc041878081cb000c2f986610c361b0c6fe8125012a11bc01f81410a6a139c22086b30fbe0402063c09508de0772024c0490192000c0638dc50bd6092a063c0c916922d3400180c90c2e1b340638d32809337e4024803f0006186c09a814d1bd637a46e284e90cce079c6bd818901ca1cd43f2414d800617ac30d83fb148a372209ac0030c3600fc0928135075237a209ac4331bf50126024800282030c1c03440df86ca164a068c52b0a6e08f41c040c7824a00fc187806909d60494781875b1dd21fec3e78173026a080c26040b98cda079a052cdd11102373a028c04100a2375a050c61f0b8d024e37a8002811713642cc405181a20142041c6f90fad0146001861b1ddd01266fc81011bc500ce67880331bda01240418041072e376a024cd370006012404180510116064c0d3408b82ca000a028c003009200cc0418df309de1f340508165014a35e41fd843b012608ac08d803f0f261c7c21683070dfe3102024c04901060c8c019805101be0922028c66d086e3752024c0831106000a019c0830066220c25c808b010e08c4028873b1bb500ce67884b9006617dc0418049010e02e420880c71b0234f42818f6303ae05341b781e910be268a0a6ce0902c2163a063c0830972059401940b98bee37741fc80b71bd234f44d1805107f2021c70480b91d521bea024c4b90066020c0b284b9029a031c0198d7b02ea17dc30d80491a66014412687be82eb031c6bd814d0f2a00cc2768e970fce1de427d816186aa29620a6c17b0065031e019861907f617dc0ba8082814b37840b28d350f2a13bc32c40499a6234fc4408d32806733c40018083006602946ea8ddd1bb201240638d74809301246e984710f8e1eea024c027010604a40248388814b0b04019c003006637546ee8dd9187a1c640528d750106000c063c377018d02960418129101a02946e940c782f2376a052c0830d22029469840338066020c030c37702f237e2019c083018e35ec0308def188237840948719006634d42388093034a06746fa4061818e35ec09180510bfa0fe404181610f2a04a47548415029a018404981c106b60a2c6f441c19a66203461440c7810604a40e086671a76031c6bf41c18bfa0cfa0d3c0a10bee19cc09880410536186c0e08505034e0e1a0e0c0410a2e15dc20d41a786d229c42d183d4832719cc0c941a58236071a0cec5fd084d066e333833e818f014406340a589da00ec049871f08860c1c29c80a507be39ba052c5fd00a210d423280a482f7028404141658536186c5574119800a0004164882881b303640d240fd823e0592072c0930a72110a05cc0950076047c0f540a9812618fa050c11900c9020e6e4808319e1027e61f84551805020e04f80030c36020c2fb82b0810706741c28ded013e000c30d80b9014203940548017009207b421680fd09d6020c23b40fd9a6602b469f40e5813e000c30d829b0172028401f80a9009209bc0f68355085a22246f480fd1a6502e605c81251bd902e604f80030c320fec01f80a9053601241b38355017234d4620842d01ca03f62778797148502e600180a9009205f441687cd0c320fec01f80fd185205ec216803f033613a427a87931a4e1f4c0468ee7190a130429580b881fb)) (q (ReplayFast.packedGroup 6 0x1734070844b1d4e17940b040e18072021c009807f8b9a00bc04480e6807b09e41b28412807300f4305803900fe03aa01cc03d0c160c0c732803d060601fc01785cd0896034401c801301c103961b881c5075a1f2a070ce8d1d1e346c73b84f1001101fe01e860b0606050201ec039010e00bc10b803d00fe03840168213042a08d4138813500be03e406e80e5071e39446d58d1d02da39e209ac02f00a60e22080c62113623b4435186970b86168439340e180fe0384075c303022103861818e65060600e40708e4e80ff00bc03f802d0426085411a827101d603e662f8e3d1a0e3304092801e81d700bc03f85cd007203e40808089005e084c11a8215005a00f42e680870c8a1af40638371078e03ac0db814d0f2214ac2748f031dd2105c20184ba8203022406840f9805e021c10b85e51e7101fe181807f1cc903862198e8c80ff0c0c727802f060600e40a58e8c8073021c017807f00723a9c02385e10bca179c036844b053a09ac13786bd07720ef435786b701f214742d3403980fe00e430540dd82c610a46d04039860600e40a340d58c42044201cc30300fe112c2e68039018e0a040a08e771c9e399468d8d6308de0ad201cc02f00fe0c0c03680130bba178c310803904c6019a01cc371010e1f2c01c83071cee393c68d809519a2049409a403982ee0f340db81af0e2e00e203fc01301aa040403f4069861e01a203fc02f010e00b410982150b9a03743d7830d0bda041c03f86bd04de03843fa8f3a80ff186c03f815081bb173401782150426021c06e808902c3041c06340dd8bba178c30d80dd07b60d441a181ac8203004c06a80fd010e04040a3c1410223044473241419c9e032c6b140c784de031c1354101805e0be417f80e781a2039a06ec10701ee09d413d826500ea079406e40f78ec2031c1b340e7820e039c06d807503fa0dc40f2836701bb06dc0d780b10afe03dc2af85c312cd0356009802f0202085407e8271042608d401680d51a3631ac24c801f19a10356009810101fa02240178213046a173401680d11cca3a1c68d8c6b01ba334202fc0d50c82017a080c10105fe0be41818087005e085c073807500a605040888e3f1b3e02d46aa41418bda0dc400d85e50bce09b413786bd078e0f0435786b7036e1b1450341119cee038c6d44101810e00bc1c4821700a503f6181802f08b1007e3d483ff003d038e022800e814318bc07e40598e661712009c0130d52004c142801300b20f3c07482830b9a074c05780411cc9016602c801301d20a0c1e785cd03a602bc72740598142004c1e780e9050617340e980af0cde04ac1fe86f502222fb468d8059024236bc6d88c9708aa07da02cc05902e102be09584df0fa102860098e770cde0ff426f8f8d0a1218ac18182050d0e1b8430085e88027038c05080131c95028607180a10026187c2358e4e8143004c0a0861f005e021c0808389014e09d42e6803107f6004c0448bed014214b435e80af06ce0a0472786630c560c0c7a782af046a1804295821d0d0e1e442698ee9097e12ec091814709d2366a080c0130282004c72785090c5609d411a85cd0506022412c8075020205846828e4d02fe32ea0b0ce3b1a0632e462c80dd1c8d050672785cd0a1218ac0448253027502660f283ee80270264009861f08d63a0a09bcd0f198e3564046800a8153008c0108c0a81330a0c00980a9032e00bc1668099028204dc0118c0c8283065c0178021026f0214147861f024a11ac68d8e8d19a202540a040a980260a0c2cb85ef0112085c0b0861d05c2076c235884f0b9a039c03a837306ce0f1c09b80cb03c205940548cde82cb032c092833d1ad905862f783f91e9e39da0a0c311037504ee29681f080db1734128844b00e9004e2e6861f0346022400986630a1218ac181813b04ea14b411a82590c8a07c4036803d02822ff41b3833f055e0a0430087770a56087426987911dd2398409284be828304040a087890f221f7c6838e631982195c72c41419a16331472e817f1cd501b604485cd0c3e068c009850904ea14b40f883030c8a18ac12c82350276198c017804502820fec5fa836703ea0cfc4ac8fa9050218041e987910eaa0534219831102c210b4010889d00da1dcc5044141808a198c30f81a3020205343c487910f1e3c0c40d81411a2e13c40d8414d9a3a31b474480dd19a5004e73280890b9a039c03a8013029a3a342198e8282c330d41048c0a829b02242e682cd01ce01d4009861f034600bc10b845d0a060cb47468e83062213a416784091419052e02281690fae13d4635401386e6187c017866917da1c4c37888fd0dd20e8c009414186220b3c27484d312d904ee315825304b20c0c33180890bda2794361813b09c20f5c38886af0666281c2b9413b8bda279436184e10d0a01d438986930f060eba09bc12710f104d601181ba815f1874093855d0e4a165443a84970b5e16fc0574059880e0162099c4ed0a2215b2080c3730c3e17ac38a829f0c96040432d84930b7e16845f741118b9a02240738107077e01d2080c1a10ca503ae0228ee3043a0c1c14083cc81cf09d41298a2c81cb04940918d9681b301c4135403d807a036206dcb0304f6094c0fe40d9808a1142069c7910f4e15aa068c1a10c36189c13780c784ea0dc403a40c38422094c061406387c6018a035c0410275) (ReplayFast.packedGroup 6 0x142a031c01907f60f940c2806308b5015631180cf0176061c08480c50d9a0ff40688071004a0cb42f285e100aa01d414a82c3058e192c0e280e10dbe04140df885510a6086442b40bb82121462012c07107fa034400b85e707f2178407580e5000a042475d80f103ca0c9c2d58b5507fa034403883270212006401280bd01762a3c2dd8074817b03dc0e580bc81ef0ff42f383fb0bc2157c299859f0d6d0396075800507fa005c2f383f90bc204243d680f101ca0f2c2d540eb800a01be2f28025020e09f4037826c8177072415b884880e3005c06e80eb0176001408480e50e0200642f385e500e2056c17240bb81d6179c00c82e702ba0b8c00b85e5004a0dac03a810f04ee02ec135813d0fdd03ae17683eb0032179c17182e5000a03ac079c34506860202075c3b9004a0b7c03a83931091039e08480170722039c24e884500e9039e1a583490101039600b83c1078603c2070c01907f600940da85510af61dba06ec5e70bca079a068c5e101a103662e885d316c10356048819e81a7089c10740c196aa2abc6e840b788c602da04dc03302fa0a6c066826e80f304ac1db8559163611e403c406b825a01aa019c03f006604e4060809a81a3091401f409f807e027c01980c182620302067c00b0009024e19c8460809f013c067800b0125033e0058003000a0a845aa8d7b0016038c6f6404f80160014166843b0152064402d804f1af60214147801d001600142ea84230b7200dc621404f824e002c0028b550502013c1fc828f003a28446518091105634da065c2a111f6213439740c3871e101c2068118808f0a8447d809d0912063c0238820817f02fc09081251b1102fe6c281231c1902de2278ec9089902ce1fe83a08077025401d8ebf0e9d02be239864c8153002c6eb40a78f5a3aec2858b2b09023de2052c00b1af5028615680a50142157a037c395109101b6036806e81430424023848f01e501fe014807e811f199445f408b811609d4353821080ff094403f808b8c3e022c13c813a8117036410a407f84aa274a037c62106fa16542ae8b55081e063414e81d880db1c942ca855d06fa2d5432383a680cf0bd43338067002227fc10a86011331019e03382f50cce1cac3d5836b06c201d432a86c905ba0a22033c27504a61d6200fc5eb13f6184c32d84388027096406780668017002c142801f0016004c01c8e4e8047225c44c8978803f007c0058013004609ec28983fd025625ac017806d0b9a2c0c01681a3016601bc07285e30d6a02fc0e8814508b61bdc26740238046004c005804100723992011c023003d017e0c1805e8047004c005803902560ff40178ea700fe01140178e771ac6346c668811d01a60254011407f8b9a112c022800b02560ff40178ea7002618841fa805900fe358c6d48cd1023a216c034407f81a2014a02fc12b0b92022a011c0231de5016626f83030fd1012e1fe8f6e803f002c0af8e4f0096002c09583fd005e006c018815f1ac61734044811d061e041c089800b02be358c08e80890b9a04ac020802f18d639940108cd100be0164449801e80bf034407b8e87044a39da029c041025d012e0058217005e04ac02083fd1e7100e626f85090c563e340578665040a0e7c756401f85d20c0c2648d628017002c106800b0252029a005c03900162724741400b8072007c01c8e4b002600e4054800b0096368c6668e8511d6023c08a404b8b9a00bc00580390202012c02c400b8072002c00fc68d1d05002e00580e70141002e093802f0072002c1478e830a1218ac7258d5f1a2e33346338271046a047400f400b824e004c03f805f007202a40178127042e014c00d85e5016e0734725800b1abd02de09b8e4280bf00bc0938013042e0e2403f805280970c0c7414039810e00e402f80a7009600bc46440a7805e0bcc01681570b9a040402c405f842e004c01c802f010e0a3c02f827b0f6a028405389c9037a0352053c0b701fd028613d802f018501ee0d080c680bf021c01c87b5005e0a3c2e6807b0202028402c82e90606037402f8d630992393a050c08700f6173401c87b5005e0a3c0098217016e03ac07f407b8112029c03d803907f2021c017801b006217343da828f0026034406a862b046a032c0708e451ca2028472940e1823e0c3c10f87910f1e3ba409981b319a61b6468e40cb9ab635946a68d6719be12d46b040a780720fe4043802f00360a3c10b80b70c42029c13a80cb07b60be4153821304de0d3c0a781490b0a06a422788751dad032e01c83f9010e00bc00d8621014e09d403d80310b9a1ed414780f700ea0a041e38261036e14ac0a0862b046a08743c88ee901c2047c06584c109da3942070c1e11a9a322c66f81250b1501ee0448013005e021c01c87b501fa173414780d100f603567478e4f1a3631ac6b18e871cee14d408e8021104d01ee00980fd028100e601c82f3005a00bc043803905e6055c2e681010c16016201cc0e10072272406a81a280731734070802f0072021c080810701f201b475380470fe2179413783bd01e20444315830300f61eba07cc08701c204042e6802f00b20c0c07c405980b21eba07cc5cd01c203e40884101805e0be4186821281f3038404380130c42210c075c141005e18ac186802f060604042e286e30769039e13d802f038a042c2e68bcb03f9038601c8087005e))) (q (q (ReplayFast.packedGroup 6 0x7e1fd809a8037006c01f401d8b7600ac30d866707be0bdc0bc8a45010a0ee41b0802500ea1b241a1801e800f001c717401b809a01b200bc02f00dd004e2f584730c950046000800b00a100360548001800200443a8801106060be4000802f03320bfc03a8297001a017c000400d8ace20ec192800c8023027c000400d801a091c2f880fb066a036450b400d80ce2edc19a8b60800336e400e80171c1e00040088033001a049406180128003000471640138066049400080111c5e003400d8e21073631440098e30803b009c0064001803a000401e8038803b38bc0de861b00220004019800d003638842e782a11c6601ec29a81c3015605640208c86802300bc00d8e210122025467d8e2f000227546578031005900066c58db9005e00cc006801b1c42007420c8cfb000238cc6dc82830022022a00ec01b1c4200cc7178db9000238cc141800d015601fc0114001801a000400e80278086350a000c01b1c4200cc000800f1b15008e67d834d1a85007600b8027017e00cc006801b1c4202b467d801d012e018c6bd827b0d1636342028d28803b00cc00b8027017e006c710853500e5005e717804b002e38bc3338033001a104400d8e2100e212546bd823b1a59005e717801d000e269c07780170045012e01780068083006c7108091001a173c719853502b2350a006ce17001a00ca01cc08900b500ce71480278082385c01383fd011e38ba013c04100e2009c074803280630c0406d40279c5e009c7168d8b0036388404b83fd0cbe00c40364027808201c2011c01d134e0194002401b8046006c35480270096027471780390009012e011801b0d5201040388033807238ba013c0b100361aa401180b30066012c013805301fd009e00d8023004e015c717405380361aa401180b30096075404680b100660dfc02c80231c5d012e00d86210096008c00d80b10c4201740538e2e806702cc3108053006601e202ec0b3008217242e885c100ba01e405b40a78082029c34d85148163006c3f980b101660012058c02300361fcc02080b1013a01c2058c7f3000900460088100814f00440c540a18022175204dc0110e5d023600883f4810f00443f8408580221afa040c0110f6901be00883b080ab004402a406d80223b2a032c0111d4d006e00d80231c5100ce2df85c30aa62c52011c621004600ca00dc0650035019e12185f100dd019625c8023007d006e04280110036019471780670335006e707800d00da006c70b406d8c42114c00683b50a5625e42328087024a385c0a183fb010238c200dc08d003601b2046c0850c42068c00883fb010a1ac467d8087024a18847178caf07f6023406189bb1c6101b603688b71c5d01b60428621034633ec042812500da32d462a87a902a638ba036c087024a030c0468cae80370fec04280470c42068c2088d43016a38bc4dd8e2d1b1638c4036801b1c65021e008808500620fec7654085800a011c006807080f702c4063405f8c36026a02ec02700bd016e30d807a8077002c45940258016009200dc125087900360068db9002200bc147400d800a021400683f90076016c00d8a3280b70b44717403b8cce38ba00dc0110bc60994105801a801b004413d8cfb04e209e4006879d015618846a18caf00220fe4017808d1c5e383c08182071c61003602d80ab1c4218c404a804107f2028404389970062350c08f803b001a1f8402e8c510f5232dc658861f011201ea043c0bf010d028605586310a3e16e2043cc330f52324a042c0050a1238ba00cc8fb0005005623280ae8023021c09580bd0016021405d81270142004400c80a7000a000c6bc801511f637841aa80970d0622bc06581ee817b02847144085810a02ee0948e4a814f37540058e14802b029c08b40119a6e005400882011a6e002c6a140b184f2086a053c0470009028640c803e80af04c409f84df00ae0bdc1ac402383321884123809b004602845dd80d316e102862f882470c1e03345db81548133002c06481b8810326ec717406f976e183a031c09713ed015606b80178bca068c01283fd01a20fe40388005002e0fac1ed83fb11f60a8407380a6802f00941fe80d107f201c42dd83f907fa0344012808100e201bc1fd876b055a35ec00b80630009005e00b81a100aa218407683fd01a233ec0eb8d42810302640408075021e09dc28c409987fa034403180de810317941b8808104dd01be037800481030f1c1f7406f80de060412e808080df17940378483056501c60018db480c717941f1806f175101562f28ba904de0ef403a4025804a015400283fd0bce0fe42f0806301e61acc2d484ff0a360a92031c35106a6020202ac07107fa03441fc8503065a0154031805507fa0344038832d1a6a0ff41fc85030175015669e83fd01a201c419683f90a06015405e8ddc80ab0ff46f9402580e20ff406883f9004a140c1968055000a026469e8df300e20ff41fc83fb018a39047388e5d061e14d443280a100de02c475d40c580e202f62758863061e373a04cc07107fa0094068832d07f2140c0318099017734c42748863062234ba04cc3fd1a69018e1fe83f9062a218c27784ed1ba90156067805500c601bc3d6406380aa033c1ec810c80ab033c02a8375013101560678109002e015403780f480ab033c02a84a70a15015606783f907f6018c02a86ef08b6) (ReplayFast.packedGroup 4 0x37b2004c42d001221a400b4009802200040058005000623ec00480e3014a0ddc1c28001006e10b400480e3014a005400bc001001634da00ac0010016000c30d8005054213ac3e780931e0601a40604009800200dc216800b0006186c00288fb008e00241bb8dc508fe34cc44d806880130044000800b000600140238009085a1e5433b8d32801300040058003000a1a2c47d83930542011c00484d30ad20df41b982c7014a01d407185bd1bcd00260048001001637ea004c42d0822000401b800b13de1f5c001861b006a00040058df90bd6000400580051b920074004400780020044003800b1b8e00440058c41022e0154004c5eb0d16186c47d82a1072602bc009848f0dcd001e003800b0012015400b8c3d00aa005200bc00b187d005600580e31af600541bb8018802b002c61d4009800e005c00580230152038c6bd80030d16186c47d82a106ee0d942e785eb1ba2005400440238016374c01d800b008a37140018c9f010623ec6f583770572029200dc0dd0ca1005e00380170136002c6ee800b1bd2179c2f2800b01c635ec0f38dce802f002c62440078046006c0038011007e38bc00180491b65001e00b802f010e001c626401b80220fec012801b189d00960088087005200fc6da40238046002c1fd809b1879008e00580470005)) (q (ReplayFast.packedGroup 3 0x4005804f000a23ec1aa8077001a004c6258535111e30a2009c0010016001402a88fb00ee003407180a506e21a2c1c982a10c3617ac0578013091e131413f825b1bf10056000800b1b91002600c8009001a00040058005014200540008037002e0494027800b1946035429a8dfc802f000400580171b910066004800d0002002c002807d002a005c000800b1b8a0024006800500ee379c6f283f9006e11a404c89bb1bd637a401a881f014634ca00bc0010016005c6f18001002a00240068021006e002c00280a1084616e403080a4802f00040418009001a002c0358004802b004400a40098022002400ac0010016) (q (ReplayFast.packedGroup 2 0x340018007002e0044000800b0106020400680030c3602e43ca80a5000a01540078ca101aa34d4000800b0236006c6bd40198002002c00a801f00090056000800b1885004e00480130002002c0028003001a0fe404d8001001600246214013802a004c00bc001001600140238de280270044000800b1bda) (ReplayFast.packedGroup 0 0x2400980010006011400680810029000e00c801500020b3400580050102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29998 : (runProg 6 (evenMask 217) (s29998,get4 s29998 0) p29998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h85 h98 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5658,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1725 34),Z6716,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u116 Z2663 116),(R Z7562 u18 18),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z188,Z4763,Z188,Z188⟩,⟨Z1148,Z5970,Z1148,Z1148⟩,⟨Z2013,Z6899,Z2013,Z2013⟩,⟨Z2988,Z7817,Z2988,Z2988⟩⟩,⟨⟨Z375,Z5059,Z375,Z375⟩,⟨Z1351,(R Z6266 u75 75),Z1351,Z1351⟩,⟨(R Z2238 u75 75),Z7106,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u74 Z605 74),Z5255,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1520 32),Z6498,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R Z7409 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3858,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z962 u17 17) u51 51),Z5693,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1808,Z6744,Z1808,Z1808⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7607 u54 54) u118 118),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z258,Z4820,Z258,Z258⟩,⟨(R u85 Z1190 85),Z6050,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2047 48),(R Z6952 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3035⟩,⟨⟨(R u1 Z423 1),Z5103,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1399,Z6314,Z1399,Z1399⟩,⟨(R u112 Z2279 112),(R Z7170 u58 58),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3264⟩,⟨⟨Z641,Z5280,Z641,Z641⟩,⟨(R u96 Z1560 96),Z6572,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R (R Z7463 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1016,Z5730,Z1016,Z1016⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6799 u18 18),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2830,Z7703,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u69 69),Z4880,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z6112,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7004 u54 54) u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨(R u74 Z502 74),Z5146,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1440 96),(R Z6358 u18 18),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R Z7324 u75 75),Z2327,Z2327⟩,Z3325⟩,⟨⟨Z695,Z5362,Z695,Z695⟩,⟨(R u96 Z1603 96),Z6616,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7500 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩⟩,⟨⟨⟨Z156,Z4236,Z156,Z156⟩,⟨(R u85 Z1070 85),Z5827,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6853 u58 58),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R (R Z7777 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,Z4970,Z332,Z332⟩,⟨(R Z1301 u81 81),(R Z6158 u58 58),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u74 Z2178 74),(R (R Z7065 u58 58) u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3139⟩,⟨⟨Z520,Z5225,Z520,Z520⟩,⟨(R u85 Z1497 85),Z6416,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2343,(R (R (R Z7388 u54 54) u75 75) u118 118),Z2343,Z2343⟩,Z3395⟩,⟨⟨Z748,Z5554,Z748,Z748⟩,⟨(R u96 Z1647 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2513 113),(R Z7539 u18 18),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,Z5669,Z923,Z923⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6723,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u116 Z2673 116),(R Z7566 u18 18),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z192,Z4772,Z192,Z192⟩,⟨(R Z1172 u21 21),Z5998,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2019,(R Z6923 u75 75),Z2019,Z2019⟩,⟨(R Z2997 u114 114),(R (R Z7844 u54 54) u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z380,Z5063,Z380,Z380⟩,⟨Z1362,(R Z6280 u75 75),Z1362,Z1362⟩,⟨(R u48 Z2248 48),(R Z7142 u58 58),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3228⟩,⟨⟨Z619,Z5259,Z619,Z619⟩,⟨(R u32 Z1532 32),Z6506,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2389 112),Z7416,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z5697,Z980,Z980⟩,⟨Z1817,(R (R Z6765 u18 18) u75 75),Z1817,Z1817⟩,⟨Z2797,(R (R Z7613 u54 54) u118 118),Z2797,Z2797⟩⟩,⟨⟨Z267,Z4825,Z267,Z267⟩,⟨(R u32 Z1206 32),Z6074,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R Z6957 u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3043⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5127,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1408,Z6322,Z1408,Z1408⟩,⟨(R u112 Z2287 112),(R Z7294 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z654,Z5289,Z654,Z654⟩,⟨(R u32 Z1574 32),(R (R Z6584 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7480 u54 54) u58 58) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1022 116),Z5741,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1918,(R Z6804 u18 18),Z1918,Z1918⟩,⟨Z2834,(R Z7709 u58 58),Z2834,Z2834⟩⟩,⟨⟨Z303,Z4910,Z303,Z303⟩,⟨(R u96 Z1244 96),Z6126,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,(R (R Z7011 u54 54) u118 118),Z2130,Z2130⟩,(R u116 Z3093 116)⟩,⟨⟨(R u74 Z506 74),Z5171,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1450 96),(R Z6369 u18 18),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,(R Z7330 u75 75),Z2331,Z2331⟩,Z3331⟩,⟨⟨Z705,Z5453,Z705,Z705⟩,⟨(R u96 Z1607 96),Z6626,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7517 u18 18) u54 54) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5831,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1983,(R (R Z6874 u54 54) u118 118),Z1983,Z1983⟩,⟨(R u113 Z2930 113),(R (R Z7790 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z343,Z5001,Z343,Z343⟩,⟨Z1307,Z6166,Z1307,Z1307⟩,⟨Z2203,(R Z7082 u18 18),Z2203,Z2203⟩,Z3153⟩,⟨⟨Z525,Z5230,Z525,Z525⟩,⟨Z1502,Z6424,Z1502,Z1502⟩,⟨Z2347,(R (R Z7392 u58 58) u75 75),Z2347,Z2347⟩,Z3427⟩,⟨⟨(R Z771 u75 75),Z5564,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1651 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7544 u18 18),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5679,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,(R Z6728 u58 58),Z1765,Z1765⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7587,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4778,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1180,Z6014,Z1180,Z1180⟩,⟨Z2024,(R Z6931 u75 75),Z2024,Z2024⟩,⟨Z3006,Z7851,Z3006,Z3006⟩⟩,⟨⟨Z401,Z5067,Z401,Z401⟩,⟨Z1375,(R Z6288 u75 75),Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R (R Z7147 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3248⟩,⟨⟨Z626,Z5264,Z626,Z626⟩,⟨(R u96 Z1546 96),Z6520,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),Z7421,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3867,Z88,Z88⟩,⟨(R Z986 u81 81),Z5703,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1852 116),(R Z6777 u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7625 u54 54) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z287,Z4846,Z287,Z287⟩,⟨(R u32 Z1216 32),Z6086,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z6967,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3048⟩,⟨⟨(R u65 Z452 65),Z5137,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1412 u75 75),Z6334,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2310,(R (R Z7311 u18 18) u75 75),Z2310,Z2310⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z666 u69 69),Z5299,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1579 32),Z6594,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R Z7486 u58 58),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5745,Z1027,Z1027⟩,⟨(R Z1923 u69 69),(R (R Z6813 u54 54) u118 118),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2838,(R (R Z7725 u54 54) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z310,Z4925,Z310,Z310⟩,⟨(R Z1275 u17 17),Z6138,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2135,(R (R (R Z7028 u54 54) u58 58) u118 118),Z2135,Z2135⟩,Z3109⟩,⟨⟨(R u74 Z510 74),Z5185,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1457 96),(R (R (R Z6382 u18 18) u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2335,Z2335⟩,Z3339⟩,⟨⟨(R u74 Z715 74),Z5524,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1629 32),Z6640,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),(R Z7521 u18 18),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3645⟩⟩,⟨⟨⟨Z174,Z4739,Z174,Z174⟩,⟨Z1095,Z5857,Z1095,Z1095⟩,⟨Z1993,(R Z6882 u58 58),Z1993,Z1993⟩,⟨(R u113 Z2937 113),Z7796,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z347 u69 69),Z5023,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1340,(R (R Z6238 u18 18) u75 75),Z1340,Z1340⟩,⟨Z2212,(R (R (R Z7090 u18 18) u54 54) u118 118),Z2212,Z2212⟩,Z3157⟩,⟨⟨Z534,Z5234,Z534,Z534⟩,⟨(R u85 Z1506 85),Z6436,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2351 48),(R Z7398 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨(R Z775 u75 75),Z5577,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1655 96),Z6698,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7549 u18 18) u58 58),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5684,Z941,Z941⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6734 u18 18),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R Z7602 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4782,Z247,Z247⟩,⟨(R u85 Z1186 85),(R Z6038 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),(R Z6946 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z406,Z5071,Z406,Z406⟩,⟨Z1385,Z6298,Z1385,Z1385⟩,⟨(R u112 Z2269 112),(R (R Z7163 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3259⟩,⟨⟨Z633,Z5271,Z633,Z633⟩,⟨(R u96 Z1556 96),Z6528,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z7441 u58 58),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3872,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z997,Z5707,Z997,Z997⟩,⟨(R Z1866 u98 98),(R Z6793 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2821,Z7632,Z2821,Z2821⟩⟩,⟨⟨Z293,Z4862,Z293,Z293⟩,⟨Z1224,Z6100,Z1224,Z1224⟩,⟨Z2083,Z6984,Z2083,Z2083⟩,Z3052⟩,⟨⟨(R u74 Z492 74),Z5142,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1426 32),Z6344,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,(R (R Z7316 u18 18) u75 75),Z2314,Z2314⟩,Z3321⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨(R u96 Z1599 96),Z6602,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z7496 u18 18) u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3613⟩⟩,⟨⟨⟨Z152,Z4148,Z152,Z152⟩,⟨(R u116 Z1031 116),Z5823,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1959,Z6831,Z1959,Z1959⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7771 u54 54) u118 118),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z320,Z4931,Z320,Z320⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z6150 u54 54) u118 118),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u74 Z2166 74),(R Z7053 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z516,Z5202,Z516,Z516⟩,⟨Z1476,(R Z6394 u18 18),Z1476,Z1476⟩,⟨Z2339,(R Z7370 u75 75),Z2339,Z2339⟩,Z3384⟩,⟨⟨Z736,Z5540,Z736,Z736⟩,⟨(R u96 Z1643 96),Z6648,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R Z7535 u18 18),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3663⟩⟩,⟨⟨⟨Z183,Z4751,Z183,Z183⟩,⟨(R u85 Z1126 85),Z5951,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2006,Z6893,Z2006,Z2006⟩,⟨Z2979,(R (R Z7810 u54 54) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z352 u69 69),Z5043,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u74 Z1347 74),(R Z6258 u75 75),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2229,(R Z7094 u18 18),Z2229,Z2229⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z573,Z5250,Z573,Z573⟩,⟨(R u85 Z1510 85),Z6444,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2375 112),(R Z7404 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3445⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5603,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6708 u58 58),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5660,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6717 u18 18),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u116 Z2664 116),(R Z7563 u18 18),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z189,Z4769,Z189,Z189⟩,⟨Z1154,Z5978,Z1154,Z1154⟩,⟨Z2014,(R Z6917 u75 75),Z2014,Z2014⟩,⟨(R Z2993 u114 114),(R (R (R Z7824 u54 54) u58 58) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z377,Z5060,Z377,Z377⟩,⟨(R u74 Z1353 74),(R Z6268 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2239 u75 75),Z7120,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3211⟩,⟨⟨(R u74 Z606 74),Z5256,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1522 32),Z6500,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R Z7410 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3859,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z967,Z5694,Z967,Z967⟩,⟨Z1812,(R Z6745 u58 58),Z1812,Z1812⟩,⟨Z2787,(R Z7609 u58 58),Z2787,Z2787⟩⟩,⟨⟨Z261,Z4821,Z261,Z261⟩,⟨Z1191,Z6058,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R (R (R Z6954 u18 18) u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3037⟩,⟨⟨(R u1 Z424 1),Z5104,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,Z6316,Z1401,Z1401⟩,⟨(R u112 Z2281 112),(R Z7171 u58 58),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z643,Z5286,Z643,Z643⟩,⟨(R u96 Z1561 96),Z6574,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R (R Z7469 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1017,Z5731,Z1017,Z1017⟩,⟨Z1899,(R (R (R Z6801 u18 18) u54 54) u118 118),Z1899,Z1899⟩,⟨Z2831,Z7705,Z2831,Z2831⟩⟩,⟨⟨(R Z298 u69 69),Z4882,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),(R Z6114 u18 18),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R Z7006 u58 58),Z2110,Z2110⟩,(R u116 Z3080 116)⟩,⟨⟨(R u74 Z503 74),Z5147,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1444 96),(R Z6360 u18 18),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2328,(R (R (R Z7327 u54 54) u75 75) u118 118),Z2328,Z2328⟩,Z3326⟩,⟨⟨(R Z697 u10 10),Z5368,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1604 96),(R Z6618 u58 58),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),(R Z7513 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩⟩,⟨⟨⟨Z158,Z4492,Z158,Z158⟩,⟨(R u85 Z1072 85),Z5828,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6855,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),(R (R Z7787 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z333,Z4993,Z333,Z333⟩,⟨(R Z1304 u81 81),(R Z6160 u58 58),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u74 Z2181 74),(R Z7066 u75 75),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3147⟩,⟨⟨Z521,Z5226,Z521,Z521⟩,⟨Z1498,Z6418,Z1498,Z1498⟩,⟨Z2344,(R (R (R (R Z7389 u54 54) u58 58) u75 75) u118 118),Z2344,Z2344⟩,Z3397⟩,⟨⟨Z749,Z5560,Z749,Z749⟩,⟨(R u96 Z1648 96),(R (R (R Z6678 u54 54) u58 58) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z7541 u18 18) u54 54) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5671,Z926,Z926⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6724,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u116 Z2674 116),Z7580,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z193,Z4773,Z193,Z193⟩,⟨(R u85 Z1175 85),Z6002,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2021,(R (R (R Z6927 u54 54) u75 75) u118 118),Z2021,Z2021⟩,⟨(R Z2998 u114 114),(R (R Z7845 u54 54) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z382,Z5064,Z382,Z382⟩,⟨Z1363,(R (R Z6281 u58 58) u75 75),Z1363,Z1363⟩,⟨(R u48 Z2249 48),Z7143,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3234⟩,⟨⟨Z620,Z5260,Z620,Z620⟩,⟨(R u32 Z1533 32),Z6508,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2390 112),(R (R Z7418 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z983 u81 81),Z5699,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R Z6766 u75 75),Z1818,Z1818⟩,⟨Z2807,Z7617,Z2807,Z2807⟩⟩,⟨⟨Z270,Z4840,Z270,Z270⟩,⟨(R u32 Z1209 32),Z6076,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z6958 u18 18),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3044⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5132,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1409 u75 75),Z6324,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2295,(R (R (R Z7302 u54 54) u75 75) u118 118),Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z656,Z5291,Z656,Z656⟩,⟨(R u32 Z1575 32),Z6588,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5742,Z1023,Z1023⟩,⟨(R Z1919 u69 69),(R Z6805 u18 18),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2835,(R (R Z7713 u54 54) u118 118),Z2835,Z2835⟩⟩,⟨⟨Z304,Z4912,Z304,Z304⟩,⟨(R u96 Z1245 96),Z6128,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z7014,Z2131,Z2131⟩,Z3101⟩,⟨⟨(R u74 Z507 74),Z5178,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1451 96),(R Z6370 u18 18),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z7331 u75 75),Z2332,Z2332⟩,Z3333⟩,⟨⟨Z706,Z5459,Z706,Z706⟩,⟨(R u96 Z1608 96),Z6628,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R Z7518 u18 18),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3633⟩⟩,⟨⟨⟨Z164,Z4628,Z164,Z164⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5836,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1984,(R (R (R Z6875 u54 54) u58 58) u118 118),Z1984,Z1984⟩,⟨(R u113 Z2933 113),Z7792,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z344,Z5007,Z344,Z344⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z6168,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨Z2204,(R Z7084 u18 18),Z2204,Z2204⟩,Z3154⟩,⟨⟨Z529,Z5231,Z529,Z529⟩,⟨(R u85 Z1503 85),(R (R Z6430 u54 54) u118 118),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2348,(R Z7394 u75 75),Z2348,Z2348⟩,Z3428⟩,⟨⟨(R Z772 u75 75),Z5565,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1652 96),(R (R Z6688 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7545 u18 18),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5681,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1787 u33 33),Z6729,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7597,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R u1 Z205 1),Z4779,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1181,(R Z6018 u58 58),Z1181,Z1181⟩,⟨Z2025,Z6933,Z2025,Z2025⟩,Z3009⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨Z1376,(R Z6290 u75 75),Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R Z7149 u58 58),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3250⟩,⟨⟨Z628,Z5265,Z628,Z628⟩,⟨(R u96 Z1547 96),(R Z6522 u58 58),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z7422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u81 81),Z5704,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1854 116),Z6780,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2816,(R (R Z7626 u54 54) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z289,Z4848,Z289,Z289⟩,⟨(R u32 Z1218 32),(R Z6090 u58 58),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6968 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3049⟩,⟨⟨(R u74 Z488 74),Z5139,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1419 32),Z6336,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2311,(R (R Z7312 u18 18) u75 75),Z2311,Z2311⟩,Z3318⟩,⟨⟨(R Z668 u69 69),Z5302,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z6596,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),(R Z7490 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3572⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4128,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u116 Z1028 116),Z5746,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,(R Z6815 u58 58),Z1924,Z1924⟩,⟨Z2839,(R (R Z7726 u54 54) u118 118),Z2839,Z2839⟩⟩,⟨⟨Z314,Z4926,Z314,Z314⟩,⟨(R (R Z1276 u17 17) u57 57),Z6140,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2136,(R (R Z7029 u54 54) u118 118),Z2136,Z2136⟩,Z3115⟩,⟨⟨(R u74 Z511 74),Z5186,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1458 96),(R (R (R Z6384 u18 18) u54 54) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R Z7366 u75 75),Z2336,Z2336⟩,Z3352⟩,⟨⟨Z721,Z5526,Z721,Z721⟩,⟨(R u32 Z1633 32),(R Z6642 u58 58),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),(R Z7531 u18 18),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3647⟩⟩,⟨⟨⟨Z177,Z4742,Z177,Z177⟩,⟨(R (R (R Z1120 u18 18) u21 21) u54 54),Z5883,(R (R (R Z1120 u18 18) u21 21) u54 54),(R (R (R Z1120 u18 18) u21 21) u54 54)⟩,⟨Z1995,Z6883,Z1995,Z1995⟩,⟨(R u113 Z2939 113),(R (R Z7798 u54 54) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z348 u69 69),Z5024,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1341 74),(R Z6242 u75 75),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2217,(R Z7091 u18 18),Z2217,Z2217⟩,Z3158⟩,⟨⟨Z536,Z5242,Z536,Z536⟩,⟨(R u85 Z1507 85),(R Z6438 u58 58),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2352 48),(R Z7400 u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z777,Z5580,Z777,Z777⟩,⟨(R u96 Z1656 96),Z6700,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2612 113),(R Z7550 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3855,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z957 u17 17),Z5685,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1796,Z6735,Z1796,Z1796⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7603,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z249,Z4783,Z249,Z249⟩,⟨(R u85 Z1187 85),Z6042,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2038 48),(R Z6948 u18 18),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3026⟩,⟨⟨(R u1 Z417 1),Z5072,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1388,Z6300,Z1388,Z1388⟩,⟨(R u112 Z2273 112),(R (R (R Z7164 u54 54) u58 58) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3260⟩,⟨⟨Z634,Z5272,Z634,Z634⟩,⟨(R u96 Z1557 96),Z6530,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),Z7442,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5712,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1871,(R Z6795 u18 18),Z1871,Z1871⟩,⟨Z2822,Z7697,Z2822,Z2822⟩⟩,⟨⟨(R Z294 u69 69),Z4868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1229 96),(R Z6106 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6987 u54 54) u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R (R Z3074 u52 52) u58 58)⟩,⟨⟨(R u74 Z495 74),Z5143,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1430 32),Z6346,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,(R (R (R Z7317 u18 18) u58 58) u75 75),Z2315,Z2315⟩,Z3322⟩,⟨⟨Z679,Z5306,Z679,Z679⟩,⟨(R u96 Z1600 96),Z6604,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),(R Z7497 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3614⟩⟩,⟨⟨⟨Z153,Z4172,Z153,Z153⟩,⟨(R u116 Z1034 116),Z5824,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6834 u54 54) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u116 Z2872 116),(R Z7773 u58 58),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z321,Z4932,Z321,Z321⟩,⟨Z1281,(R (R Z6152 u54 54) u118 118),Z1281,Z1281⟩,⟨Z2168,(R (R Z7054 u18 18) u75 75),Z2168,Z2168⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z517,Z5203,Z517,Z517⟩,⟨Z1482,Z6406,Z1482,Z1482⟩,⟨Z2340,(R (R (R Z7372 u54 54) u75 75) u118 118),Z2340,Z2340⟩,Z3385⟩,⟨⟨Z737,Z5541,Z737,Z737⟩,⟨(R u96 Z1644 96),Z6650,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R (R Z7536 u18 18) u58 58),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3665⟩⟩,⟨⟨⟨Z184,Z4756,Z184,Z184⟩,⟨(R u85 Z1127 85),Z5954,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2007,Z6894,Z2007,Z2007⟩,⟨Z2982,(R (R Z7811 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z353,Z5046,Z353,Z353⟩,⟨Z1348,(R Z6260 u75 75),Z1348,Z1348⟩,⟨Z2232,(R (R Z7102 u54 54) u118 118),Z2232,Z2232⟩,Z3191⟩,⟨⟨(R Z588 u10 10),Z5252,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1511,Z6445,Z1511,Z1511⟩,⟨(R u112 Z2376 112),(R (R (R Z7406 u18 18) u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3446⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5624,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6710,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z7559 u18 18) u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,Z5661,Z920,Z920⟩,⟨(R u34 Z1727 34),Z6718,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u116 Z2671 116),(R (R Z7564 u18 18) u58 58),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z190,Z4770,Z190,Z190⟩,⟨Z1165,Z5986,Z1165,Z1165⟩,⟨Z2015,(R (R Z6918 u18 18) u75 75),Z2015,Z2015⟩,⟨(R Z2994 u114 114),(R (R Z7826 u54 54) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z378,Z5061,Z378,Z378⟩,⟨Z1355,(R (R (R Z6274 u54 54) u75 75) u118 118),Z1355,Z1355⟩,⟨(R Z2240 u75 75),(R (R Z7123 u54 54) u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3222⟩,⟨⟨(R Z616 u75 75),Z5257,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),Z6502,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),Z7412,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,Z5695,Z968,Z968⟩,⟨Z1814,Z6746,Z1814,Z1814⟩,⟨Z2795,Z7610,Z2795,Z2795⟩⟩,⟨⟨Z262,Z4822,Z262,Z262⟩,⟨Z1193,Z6066,Z1193,Z1193⟩,⟨(R u48 Z2050 48),(R Z6955 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3041⟩,⟨⟨(R u1 Z426 1),Z5107,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z6318,Z1404,Z1404⟩,⟨(R u112 Z2285 112),Z7172,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z644,Z5287,Z644,Z644⟩,⟨Z1572,Z6576,Z1572,Z1572⟩,⟨(R u112 Z2431 112),Z7473,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,Z5733,Z1018,Z1018⟩,⟨Z1900,(R Z6802 u18 18),Z1900,Z1900⟩,⟨Z2832,(R (R Z7707 u54 54) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z300,Z4904,Z300,Z300⟩,⟨(R u96 Z1241 96),Z6118,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2121,Z7007,Z2121,Z2121⟩,(R u116 Z3086 116)⟩,⟨⟨(R u74 Z504 74),Z5148,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1445 96),(R Z6366 u18 18),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R Z7328 u75 75),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R u74 Z702 74),Z5391,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1605 96),Z6622,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R Z7514 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z4496,Z159,Z159⟩,⟨(R u85 Z1077 85),Z5829,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1977,Z6862,Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R (R (R Z7788 u54 54) u58 58) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,Z4996,Z334,Z334⟩,⟨(R Z1305 u81 81),Z6162,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2183 u98 98),(R Z7068 u18 18),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3150⟩,⟨⟨Z522,Z5227,Z522,Z522⟩,⟨(R u85 Z1500 85),Z6420,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2345,(R (R (R Z7390 u54 54) u75 75) u118 118),Z2345,Z2345⟩,Z3399⟩,⟨⟨Z764,Z5561,Z764,Z764⟩,⟨(R u96 Z1649 96),(R (R (R Z6680 u54 54) u58 58) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2516 113),(R Z7542 u18 18),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3828,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z930 u81 81),Z5674,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z6726 u54 54) u118 118),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7581,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R u1 Z195 1),Z4775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1177 85),(R (R Z6010 u54 54) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2022,(R Z6928 u75 75),Z2022,Z2022⟩,⟨Z2999,(R (R (R Z7846 u54 54) u58 58) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z385,Z5065,Z385,Z385⟩,⟨Z1372,(R (R Z6282 u58 58) u75 75),Z1372,Z1372⟩,⟨(R u48 Z2253 48),Z7144,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3235⟩,⟨⟨Z621,Z5262,Z621,Z621⟩,⟨(R u32 Z1534 32),(R (R Z6514 u54 54) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),Z7419,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u81 81),Z5700,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1822 34),(R (R (R Z6774 u54 54) u75 75) u118 118),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7623 u54 54) u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z284,Z4841,Z284,Z284⟩,⟨(R u32 Z1210 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z6962,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3046⟩,⟨⟨(R u65 Z449 65),Z5133,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1410 u75 75),(R (R Z6330 u54 54) u118 118),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2305,(R (R Z7307 u18 18) u75 75),Z2305,Z2305⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z660,Z5293,Z660,Z660⟩,⟨(R u32 Z1576 32),(R Z6590 u58 58),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1024 116),Z5743,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1920 u69 69),Z6807,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2836,(R (R Z7723 u54 54) u118 118),Z2836,Z2836⟩⟩,⟨⟨Z308,Z4915,Z308,Z308⟩,⟨Z1254,Z6134,Z1254,Z1254⟩,⟨Z2133,(R (R Z7017 u54 54) u118 118),Z2133,Z2133⟩,Z3105⟩,⟨⟨(R u74 Z508 74),Z5183,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1452 96),(R Z6371 u18 18),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R (R (R Z7348 u54 54) u75 75) u118 118),Z2333,Z2333⟩,Z3335⟩,⟨⟨Z707,Z5487,Z707,Z707⟩,⟨Z1624,(R (R Z6634 u54 54) u118 118),Z1624,Z1624⟩,⟨(R u112 Z2479 112),(R (R Z7519 u18 18) u58 58),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩⟩,⟨⟨⟨Z165,Z4716,Z165,Z165⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5855,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1989,(R (R Z6876 u54 54) u118 118),Z1989,Z1989⟩,⟨(R u113 Z2934 113),(R Z7794 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z345,Z5012,Z345,Z345⟩,⟨(R u74 Z1336 74),(R Z6234 u75 75),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2205,(R Z7086 u18 18),Z2205,Z2205⟩,Z3155⟩,⟨⟨Z531,Z5232,Z531,Z531⟩,⟨Z1504,(R (R Z6432 u54 54) u118 118),Z1504,Z1504⟩,⟨(R u48 Z2349 48),(R (R Z7395 u58 58) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3430⟩,⟨⟨(R Z773 u75 75),Z5574,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1653 96),(R Z6692 u58 58),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R (R Z7547 u18 18) u54 54) u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5682,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6730,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7598,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z4780,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,Z6022,Z1184,Z1184⟩,⟨Z2027,(R (R Z6941 u54 54) u118 118),Z2027,Z2027⟩,Z3018⟩,⟨⟨Z404,Z5069,Z404,Z404⟩,⟨Z1380,(R Z6292 u75 75),Z1380,Z1380⟩,⟨(R u48 Z2260 48),Z7150,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3252⟩,⟨⟨Z631,Z5266,Z631,Z631⟩,⟨(R u96 Z1548 96),(R Z6524 u58 58),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),Z7435,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3869,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z5705,Z989,Z989⟩,⟨(R u116 Z1863 116),Z6786,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2817,(R Z7630 u58 58),Z2817,Z2817⟩⟩,⟨⟨Z290,Z4854,Z290,Z290⟩,⟨(R u32 Z1219 32),Z6094,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6969,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3050⟩,⟨⟨(R u74 Z489 74),Z5140,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1424 32),(R Z6338 u58 58),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,(R (R Z7313 u18 18) u75 75),Z2312,Z2312⟩,Z3319⟩,⟨⟨(R Z669 u69 69),Z5303,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1581 32),Z6598,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2458 48),(R Z7492 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨Z1029,Z5791,Z1029,Z1029⟩,⟨(R u34 Z1931 34),Z6816,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2862 u52 52) u54 54),Z7729,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z315,Z4928,Z315,Z315⟩,⟨(R (R Z1278 u17 17) u57 57),Z6142,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u34 Z2138 34),(R (R Z7030 u54 54) u118 118),(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3121⟩,⟨⟨Z513,Z5196,Z513,Z513⟩,⟨Z1466,(R Z6388 u18 18),Z1466,Z1466⟩,⟨Z2337,(R (R Z7367 u58 58) u75 75),Z2337,Z2337⟩,Z3357⟩,⟨⟨Z724,Z5529,Z724,Z724⟩,⟨(R u32 Z1636 32),(R Z6644 u58 58),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),(R Z7532 u18 18),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3649⟩⟩,⟨⟨⟨Z179,Z4745,Z179,Z179⟩,⟨(R u85 Z1122 85),Z5923,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1996,Z6886,Z1996,Z1996⟩,⟨Z2942,(R (R Z7808 u54 54) u118 118),Z2942,Z2942⟩⟩,⟨⟨(R Z349 u69 69),Z5030,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1342,(R Z6244 u75 75),Z1342,Z1342⟩,⟨Z2223,(R (R Z7092 u18 18) u58 58),Z2223,Z2223⟩,(R Z3181 u58 58)⟩,⟨⟨Z538,Z5247,Z538,Z538⟩,⟨Z1508,(R Z6440 u58 58),Z1508,Z1508⟩,⟨(R u48 Z2361 48),(R Z7402 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5585,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6704 u58 58),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2613 113),(R Z7551 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3856,Z35,Z35⟩,⟨(R (R Z959 u17 17) u51 51),Z5686,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1798,Z6739,Z1798,Z1798⟩,⟨(R u113 Z2724 113),Z7604,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z251,Z4793,Z251,Z251⟩,⟨(R u85 Z1188 85),(R Z6046 u18 18),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),(R Z6950 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3031⟩,⟨⟨(R u1 Z420 1),Z5077,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,Z6306,Z1395,Z1395⟩,⟨(R u112 Z2274 112),(R (R Z7165 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3261⟩,⟨⟨Z638,Z5277,Z638,Z638⟩,⟨(R u96 Z1558 96),Z6532,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R (R Z7456 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u52 52),Z5726,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6797 u18 18),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2823,(R (R Z7700 u54 54) u118 118),Z2823,Z2823⟩⟩,⟨⟨(R Z295 u69 69),Z4877,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1232 96),(R Z6108 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6989 u58 58),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R Z3075 u58 58)⟩,⟨⟨(R u74 Z497 74),Z5144,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1431 32),Z6348,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2319,(R (R Z7318 u18 18) u75 75),Z2319,Z2319⟩,Z3323⟩,⟨⟨Z680,Z5332,Z680,Z680⟩,⟨(R u96 Z1601 96),(R (R Z6610 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R (R Z7498 u18 18) u58 58),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩⟩,⟨⟨⟨Z154,Z4212,Z154,Z154⟩,⟨(R u116 Z1035 116),Z5825,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6838,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u116 Z2873 116),Z7774,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z323,Z4946,Z323,Z323⟩,⟨Z1292,Z6154,Z1292,Z1292⟩,⟨(R u74 Z2169 74),(R Z7055 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3133⟩,⟨⟨Z518,Z5213,Z518,Z518⟩,⟨Z1485,Z6408,Z1485,Z1485⟩,⟨Z2341,(R (R Z7374 u58 58) u75 75),Z2341,Z2341⟩,Z3392⟩,⟨⟨Z738,Z5543,Z738,Z738⟩,⟨(R u96 Z1645 96),Z6652,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2511 113),(R Z7537 u18 18),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3666⟩⟩,⟨⟨⟨Z186,Z4757,Z186,Z186⟩,⟨(R u85 Z1129 85),Z5958,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2009,(R (R Z6896 u54 54) u118 118),Z2009,Z2009⟩,⟨Z2984,(R Z7815 u58 58),Z2984,Z2984⟩⟩,⟨⟨Z354,Z5055,Z354,Z354⟩,⟨(R u74 Z1349 74),(R Z6262 u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2236,(R Z7104 u58 58),Z2236,Z2236⟩,(R Z3206 u118 118)⟩,⟨⟨Z590,Z5253,Z590,Z590⟩,⟨(R u85 Z1512 85),Z6446,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2377 112),(R Z7407 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5654,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7560 u18 18) u54 54) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3825,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,Z5666,Z921,Z921⟩,⟨(R u50 (R u34 Z1728 34) 50),Z6720,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u116 Z2672 116),(R (R Z7565 u18 18) u58 58),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z191,Z4771,Z191,Z191⟩,⟨Z1167,Z5994,Z1167,Z1167⟩,⟨Z2016,(R Z6919 u75 75),Z2016,Z2016⟩,⟨(R Z2996 u114 114),(R (R (R Z7843 u54 54) u58 58) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z379,Z5062,Z379,Z379⟩,⟨Z1360,(R (R (R Z6276 u54 54) u75 75) u118 118),Z1360,Z1360⟩,⟨(R Z2241 u75 75),(R (R Z7140 u54 54) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3224⟩,⟨⟨Z618,Z5258,Z618,Z618⟩,⟨(R u32 Z1531 32),Z6504,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),Z7415,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3861,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z979,Z5696,Z979,Z979⟩,⟨Z1815,Z6747,Z1815,Z1815⟩,⟨Z2796,Z7611,Z2796,Z2796⟩⟩,⟨⟨Z263,Z4823,Z263,Z263⟩,⟨Z1199,Z6070,Z1199,Z1199⟩,⟨(R u112 Z2058 112),(R (R Z6956 u18 18) u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3042⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5110,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1407 u75 75),Z6320,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2286 112),(R (R Z7293 u18 18) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z648,Z5288,Z648,Z648⟩,⟨(R u32 Z1573 32),(R (R Z6582 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z5738,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,(R (R Z6803 u18 18) u58 58),Z1911,Z1911⟩,⟨Z2833,Z7708,Z2833,Z2833⟩⟩,⟨⟨Z302,Z4909,Z302,Z302⟩,⟨(R u96 Z1242 96),Z6120,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2128,Z7009,Z2128,Z2128⟩,(R u116 Z3087 116)⟩,⟨⟨(R u74 Z505 74),Z5167,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1446 96),(R Z6368 u18 18),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,(R (R Z7329 u58 58) u75 75),Z2330,Z2330⟩,Z3328⟩,⟨⟨(R u74 Z704 74),Z5407,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1606 96),Z6624,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R Z7515 u18 18),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩⟩,⟨⟨⟨Z160,Z4512,Z160,Z160⟩,⟨(R u85 Z1083 85),Z5830,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1978,(R (R Z6864 u54 54) u118 118),Z1978,Z1978⟩,⟨(R u113 Z2928 113),(R (R Z7789 u54 54) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z336,Z4997,Z336,Z336⟩,⟨(R Z1306 u81 81),Z6164,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2189,(R (R Z7077 u54 54) u118 118),Z2189,Z2189⟩,Z3152⟩,⟨⟨Z524,Z5229,Z524,Z524⟩,⟨(R u85 Z1501 85),Z6422,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2346,(R (R (R Z7391 u54 54) u75 75) u118 118),Z2346,Z2346⟩,Z3424⟩,⟨⟨Z765,Z5563,Z765,Z765⟩,⟨(R u96 Z1650 96),(R (R Z6684 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2518 113),(R (R Z7543 u18 18) u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5675,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6727,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7583 u54 54) u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R u1 Z199 1),Z4776,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1178 85),(R (R Z6012 u54 54) u118 118),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2023,(R (R Z6929 u58 58) u75 75),Z2023,Z2023⟩,⟨Z3005,(R (R (R Z7847 u54 54) u58 58) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z391,Z5066,Z391,Z391⟩,⟨Z1374,(R Z6286 u75 75),Z1374,Z1374⟩,⟨(R u48 Z2254 48),Z7145,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3236⟩,⟨⟨Z622,Z5263,Z622,Z622⟩,⟨(R u32 Z1535 32),(R (R Z6516 u54 54) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R Z7420 u58 58),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3503⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3866,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z985 u81 81),Z5702,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1850 116),(R (R Z6776 u58 58) u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7624 u54 54) u58 58) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z285,Z4843,Z285,Z285⟩,⟨(R u32 Z1215 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3047⟩,⟨⟨(R u65 Z450 65),Z5134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1411 u75 75),(R (R Z6332 u54 54) u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2308,(R (R Z7309 u18 18) u75 75),Z2308,Z2308⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z665 u69 69),Z5298,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1578 32),(R Z6592 u58 58),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),(R Z7483 u58 58),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1025 116),Z5744,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1922 u69 69),Z6809,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2837,(R (R (R Z7724 u54 54) u58 58) u118 118),Z2837,Z2837⟩⟩,⟨⟨Z309,Z4916,Z309,Z309⟩,⟨Z1255,Z6136,Z1255,Z1255⟩,⟨Z2134,(R (R Z7027 u54 54) u118 118),Z2134,Z2134⟩,Z3108⟩,⟨⟨(R u74 Z509 74),Z5184,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1456 96),(R Z6374 u18 18),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R Z7352 u75 75),Z2334,Z2334⟩,Z3337⟩,⟨⟨(R u74 Z714 74),Z5501,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1628 32),(R (R Z6636 u54 54) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),(R Z7520 u18 18),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3644⟩⟩,⟨⟨⟨Z173,Z4734,Z173,Z173⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5856,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1990,(R (R Z6877 u54 54) u118 118),Z1990,Z1990⟩,⟨(R u113 Z2936 113),(R Z7795 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z346,Z5015,Z346,Z346⟩,⟨Z1337,(R Z6236 u75 75),Z1337,Z1337⟩,⟨Z2209,(R Z7087 u18 18),Z2209,Z2209⟩,Z3156⟩,⟨⟨Z533,Z5233,Z533,Z533⟩,⟨Z1505,Z6434,Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R Z7397 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z774,Z5576,Z774,Z774⟩,⟨(R u96 Z1654 96),Z6696,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7548 u18 18),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5683,Z936,Z936⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6732 u75 75),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2718 113),(R (R Z7600 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4781,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1185 85),Z6030,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2028,(R Z6943 u58 58),Z2028,Z2028⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z405,Z5070,Z405,Z405⟩,⟨Z1383,(R Z6294 u18 18),Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3256⟩,⟨⟨Z632,Z5267,Z632,Z632⟩,⟨(R u96 Z1549 96),Z6526,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R (R Z7439 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3870,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,Z5706,Z995,Z995⟩,⟨(R u116 Z1864 116),(R (R Z6788 u54 54) u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2818,(R Z7631 u58 58),Z2818,Z2818⟩⟩,⟨⟨Z292,Z4859,Z292,Z292⟩,⟨(R u32 Z1221 32),Z6098,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6970,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3051⟩,⟨⟨(R u74 Z491 74),Z5141,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1425 32),Z6342,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R (R (R (R Z7315 u18 18) u54 54) u75 75) u118 118),Z2313,Z2313⟩,Z3320⟩,⟨⟨(R Z670 u69 69),Z5304,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1582 32),Z6600,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),(R Z7493 u18 18),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3595⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,⟨(R u116 Z1030 116),Z5810,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1954,Z6817,Z1954,Z1954⟩,⟨(R Z2865 u52 52),Z7732,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z316,Z4929,Z316,Z316⟩,⟨(R (R Z1279 u17 17) u57 57),Z6144,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2165,Z7032,Z2165,Z2165⟩,(R Z3128 u57 57)⟩,⟨⟨Z515,Z5197,Z515,Z515⟩,⟨Z1472,(R (R Z6390 u18 18) u58 58),Z1472,Z1472⟩,⟨Z2338,(R Z7368 u75 75),Z2338,Z2338⟩,Z3375⟩,⟨⟨Z735,Z5537,Z735,Z735⟩,⟨(R u32 Z1642 32),Z6646,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z7534 u18 18) u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3651⟩⟩,⟨⟨⟨Z180,Z4746,Z180,Z180⟩,⟨(R u85 Z1124 85),Z5938,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2004,(R Z6887 u18 18),Z2004,Z2004⟩,⟨Z2978,(R (R (R Z7809 u54 54) u58 58) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z350 u69 69),Z5042,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1343 74),(R Z6250 u75 75),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2226,(R Z7093 u18 18),Z2226,Z2226⟩,(R Z3182 u54 54)⟩,⟨⟨Z565,Z5249,Z565,Z565⟩,⟨(R u85 Z1509 85),Z6442,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2364 48),(R Z7403 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3443⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5597,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6706 u58 58),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2614 113),(R (R (R Z7557 u18 18) u54 54) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5692,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1800,(R (R Z6743 u54 54) u118 118),Z1800,Z1800⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7605,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z256,Z4817,Z256,Z256⟩,⟨(R u85 Z1189 85),(R Z6048 u18 18),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2044 48),(R Z6951 u18 18),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032⟩,⟨⟨(R u1 Z421 1),Z5097,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1397,Z6308,Z1397,Z1397⟩,⟨(R u112 Z2275 112),(R (R Z7166 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3262⟩,⟨⟨Z640,Z5279,Z640,Z640⟩,⟨(R u96 Z1559 96),Z6570,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7458 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5727,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6798 u18 18),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2828,(R Z7702 u58 58),Z2828,Z2828⟩⟩,⟨⟨(R Z296 u69 69),Z4878,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1235 96),Z6110,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7001,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u74 Z501 74),Z5145,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1432 32),(R Z6350 u18 18),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,(R (R Z7319 u18 18) u75 75),Z2326,Z2326⟩,Z3324⟩,⟨⟨(R Z694 u10 10),Z5357,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1602 96),(R (R Z6612 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R Z7499 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩⟩,⟨⟨⟨Z155,Z4232,Z155,Z155⟩,⟨Z1036,Z5826,Z1036,Z1036⟩,⟨(R Z1974 u118 118),(R (R Z6851 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2890 u118 118),Z7775,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z326,Z4957,Z326,Z326⟩,⟨Z1299,Z6156,Z1299,Z1299⟩,⟨(R u74 Z2172 74),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3135⟩,⟨⟨Z519,Z5224,Z519,Z519⟩,⟨(R Z1490 u21 21),Z6414,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2342,(R (R (R Z7378 u54 54) u75 75) u118 118),Z2342,Z2342⟩,Z3394⟩,⟨⟨Z740,Z5551,Z740,Z740⟩,⟨(R u96 Z1646 96),(R (R Z6674 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2512 113),(R Z7538 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩⟩,⟨⟨⟨Z187,Z4758,Z187,Z187⟩,⟨(R Z1147 u118 118),(R Z5966 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2010,(R Z6898 u58 58),Z2010,Z2010⟩,⟨Z2985,(R Z7816 u58 58),Z2985,Z2985⟩⟩,⟨⟨Z356,Z5058,Z356,Z356⟩,⟨(R u74 Z1350 74),(R Z6264 u75 75),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2237 u75 75),Z7105,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z591 u10 10),Z5254,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1515,Z6448,Z1515,Z1515⟩,⟨(R u112 Z2378 112),(R (R Z7408 u18 18) u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3449⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5657,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z6715 u75 75),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u116 Z2660 116),(R (R Z7561 u18 18) u58 58),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29998 ok29998)
