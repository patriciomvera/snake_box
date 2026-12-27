import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s17914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 630578719186059272) (lf 57349) (lf 57349)) (node (lf 1062952877965025420) (lf 115454224252964) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564384981) (lf 3227975)) (node (node (lf 112709673787531) (lf 909804095509397516) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655849) (lf 1098989367538040870) (lf 3825655849) (lf 3825655849)) (lf 1056861) (lf 7600770210677578252312)) (node (node (lf 117108257235091) (lf 909808493555662868) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548465) (lf 1107996566927245386) (lf 1548465) (lf 1548465)) (lf 1135043461982617780) (lf 7527109347266800336942)) (node (node (lf 1302559) (lf 8781559988681230073878) (lf 1302559) (lf 1302559)) (lf 113813078204559) (lf 3318163) (lf 1157562552718147598))) (node (node (node (lf 4630683653) (lf 945830694041714696) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 909835981346619428) (lf 3288703017) (lf 3288703017)) (lf 104576584825608357357961242) (lf 3424597)) (node (node (lf 81604190059559036492267526) (lf 78069889269774) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228341811) (lf 135247849619506) (lf 4228341811) (lf 4228341811)) (lf 958573) (lf 7379409283991684235292)) (node (node (lf 84023517438318590189256710) (lf 7748524305053594992660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1468220762355195910) (lf 113643749955257345633878072) (lf 9371873833230728282170)) (node (node (lf 270353) (lf 130849265975322) (lf 270353) (lf 270353)) (lf 14027399313) (lf 3326231) (lf 141301337702426))) (node (node (node (lf 22541666230281) (lf 1125974681821151240) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 1108000964973576228) (lf 64324987412517) (lf 64324987412517)) (lf 6241869853) (lf 3408249)) (node (node (lf 82209907356971112272592904) (lf 78072305451022) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094074909) (lf 1098987168514752580) (lf 4094074909) (lf 4094074909)) (lf 137454927315146) (lf 6715371534432717832222)) (node (node (lf 13745439023113) (lf 1071939182068449302) (lf 13745439023113) (lf 13745439023113)) (lf 118761216090248) (lf 1144052860663316666) (lf 9371927886321861476428)) (node (node (lf 30239724216359) (lf 111055641018394) (lf 30239724216359) (lf 30239724216359)) (lf 102762974726248130400632852) (lf 3522847) (lf 17247830066))) (node (node (node (lf 122891) (lf 76968364376076) (lf 122891) (lf 122891)) (node (lf 34638307680279) (lf 111055640870950) (lf 34638307680279) (lf 34638307680279)) (lf 6376087639) (lf 3539327)) (node (node (lf 3422773267) (lf 81366410805268) (lf 3422773267) (lf 3422773267)) (node (lf 8523341879) (lf 135247849914436) (lf 8523341879) (lf 8523341879)) (lf 1648379043718479918) (lf 7527172388865490616350)) (node (node (lf 50031738740763) (lf 82470351716374) (lf 50031738740763) (lf 50031738740763)) (lf 59928551661581) (lf 9445881521099197104318) (lf 141303082745889)) (node (node (lf 12349415560) (lf 1126029657402867738) (lf 12349415560) (lf 12349415560)) (lf 135804250415303) (lf 3506477) (lf 1157554860163170378)))) (node (node (node (node (lf 155659) (lf 639585918440816648) (lf 155659) (lf 155659)) (node (lf 3154436111) (lf 134148203626532) (lf 3154436111) (lf 3154436111)) (lf 14564368585) (lf 3244363)) (node (node (lf 112711552868493) (lf 666610812592488462) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 129749620686886) (lf 8120639513) (lf 8120639513)) (lf 1827025) (lf 8855148807692109463576)) (node (node (lf 99516339658901) (lf 81370840186900) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105529) (lf 1062964968028962898) (lf 2105529) (lf 2105529)) (lf 69827109511255) (lf 9371927869829187059758)) (node (node (lf 86440483642843358226989070) (lf 1071939182069088278) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 8781650092566125297806) (lf 3449251) (lf 141297310810134))) (node (node (node (lf 4764803079) (lf 1107960283042971656) (lf 4764803079) (lf 4764803079)) (node (lf 7583703057) (lf 1098987168514752548) (lf 7583703057) (lf 7583703057)) (lf 138003676356819) (lf 3408225)) (node (node (lf 96217938911371) (lf 1071934784022020110) (lf 96217938911371) (lf 96217938911371)) (node (lf 67623924949019) (lf 1062960569982206002) (lf 67623924949019) (lf 67623924949019)) (lf 958501) (lf 6862999529118679597084)) (node (node (lf 100615582834835) (lf 945837292588253204) (lf 100615582834835) (lf 100615582834835)) (lf 14362935495) (lf 1153058410180837560) (lf 9371927876426256826426)) (node (node (lf 1319057) (lf 111055640772634) (lf 1319057) (lf 1319057)) (lf 1522266157712302098) (lf 3195163) (lf 141303753916442))) (node (node (node (lf 110511187435657) (lf 1062924286098735112) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 134148204068900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755165) (lf 3539321)) (node (node (lf 79724190736521) (lf 7748524301755060109326) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 111057654333508) (lf 8389107741) (lf 8389107741)) (lf 68727060930637) (lf 7822176178857304195102)) (node (node (lf 84122774184073) (lf 891795194289356822) (lf 84122774184073) (lf 84122774184073)) (lf 1486237360156401674) (lf 114852675792889672121417788) (lf 9372026966613175435342)) (node (node (lf 1324087979945549830) (lf 130849266237466) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 121510330785941) (lf 3260711) (lf 141304022384690))) (node (node (node (lf 614411) (lf 76972793561100) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 111055641018406) (lf 34638307581975) (lf 34638307581975)) (lf 6376054815) (lf 9371864802941729341456)) (node (node (lf 14161191059) (lf 1125981278890573844) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 1108016358136594500) (lf 12819292319) (lf 12819292319)) (lf 111225898279994892218925104) (lf 9298059819944828796958)) (node (node (lf 85232590957988797898440714) (lf 891795194289618966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 990906280989769868) (lf 1056889) (lf 1157533965012746248)) (node (node (lf 3959808011) (lf 108856349081636) (lf 3959808011) (lf 3959808011)) (lf 118211661586583) (lf 3309875) (lf 1157562557281550418)))) (node (node (node (node (lf 872488965) (lf 675614713312362504) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 111055641018404) (lf 61026049777679) (lf 61026049777679)) (lf 14564270233) (lf 3490125)) (node (node (lf 918828891648401546) (lf 675618013994729486) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622839) (lf 1071986461069115430) (lf 16711622839) (lf 16711622839)) (lf 2105565) (lf 7379481339386699038744)) (node (node (lf 810733705035423890) (lf 891794094777991188) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 5167980613) (lf 1108015258624950376) (lf 5167980613) (lf 5167980613)) (lf 140204310192311) (lf 8043618184630142189620)) (node (node (lf 855771900802154638) (lf 2550431770) (lf 855771900802154638) (lf 855771900802154638)) (lf 5436465169) (lf 3211535) (lf 1157554856673509398))) (node (node (node (lf 2617434119) (lf 74771354501128) (lf 2617434119) (lf 2617434119)) (node (lf 16174686377) (lf 111057654333476) (lf 16174686377) (lf 16174686377)) (lf 1126021967399051474) (lf 3285391)) (node (node (lf 927837190414786698) (lf 78069889286158) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 129749620686898) (lf 137451705696443) (lf 137451705696443)) (lf 66528037642281) (lf 9371864809538799108124)) (node (node (lf 118209782161559) (lf 8781713109969049321492) (lf 118209782161559) (lf 118209782161559)) (lf 40136939708425) (lf 68727731871803) (lf 9372062984415078187066)) (node (node (lf 29139809902597) (lf 137447141064730) (lf 29139809902597) (lf 29139809902597)) (lf 119861130461395) (lf 3326235) (lf 8657600548))) (node (node (node (lf 109961364504713) (lf 666609713080860684) (lf 109961364504713) (lf 109961364504713)) (node (lf 134152768102548) (lf 1108015258624950308) (lf 134152768102548) (lf 134152768102548)) (lf 16980353243) (lf 3375485)) (node (node (lf 1204243) (lf 8707809036785230168078) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 115455700910148) (lf 12685058205) (lf 12685058205)) (lf 7315497005) (lf 6862999530218191224862)) (node (node (lf 7969822190145161576596) (lf 1062931982679572502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 120410282221707) (lf 2089087) (lf 9372081014206750490710)) (node (node (lf 22542605918217) (lf 945866977925742618) (lf 22542605918217) (lf 22542605918217)) (lf 1098999269854716052) (lf 3195179) (lf 17247830084))) (node (node (node (lf 111060205011083) (lf 1107962482066227212) (lf 111060205011083) (lf 111060205011083)) (node (lf 104465954168982) (lf 130849266237478) (lf 104465954168982) (lf 104465954168982)) (lf 14967070879) (lf 6198817661073102192664)) (node (node (lf 29139004497941) (lf 891794094777729044) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 909835983359918150) (lf 516153) (lf 516153)) (lf 68727597867093) (lf 9371864816135868874792)) (node (node (lf 33537051025429) (lf 1071939182068793366) (lf 33537051025429) (lf 33537051025429)) (lf 61028197556295) (lf 2105593) (lf 1157507577001721868)) (node (node (lf 1417261) (lf 129749620146212) (lf 1417261) (lf 1417261)) (lf 9076798002144061571222) (lf 3522871) (lf 141304022384744)))) (node (node (node (node (lf 1409392645) (lf 74769341120520) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176731410574) (lf 130849266237476) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 67626072694859) (lf 3277139)) (node (node (lf 25840603766799) (lf 78069889187854) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 115454224400434) (lf 12416524441) (lf 12416524441)) (lf 893033) (lf 9372026936926361485336)) (node (node (lf 30238650343447) (lf 1062930883168206868) (lf 30238650343447) (lf 30238650343447)) (lf 5167947781) (lf 136356019486902) (lf 8855274924974350483510)) (node (node (lf 8191210140627843072142) (lf 111055640756250) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14027448525) (lf 3440913) (lf 17247387674))) (node (node (node (lf 13745036271621) (lf 891787497708224520) (lf 13745036271621) (lf 13745036271621)) (node (lf 1378133375302656018) (lf 1126010965704917028) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 1810525) (lf 3408241)) (node (node (lf 44531361898509) (lf 78069889384462) (lf 44531361898509) (lf 44531361898509)) (node (lf 16778772667) (lf 909835981346619460) (lf 16778772667) (lf 16778772667)) (lf 1941707) (lf 9372080982320913285148)) (node (node (lf 963857191877664914) (lf 82467935698966) (lf 963857191877664914) (lf 963857191877664914)) (lf 119310502125705) (lf 139105067032763) (lf 9372026963314640552008)) (node (node (lf 3557138469) (lf 130849266090010) (lf 3557138469) (lf 3557138469)) (lf 1744981) (lf 3473693) (lf 137447141048353))) (node (node (node (lf 1812045835) (lf 675616912335618060) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 1126030756914511908) (lf 31339772796967) (lf 31339772796967)) (lf 16980353229) (lf 3473789)) (node (node (lf 5570207763) (lf 675621310382129172) (lf 5570207763) (lf 5570207763)) (node (lf 4228341791) (lf 1126015363751493700) (lf 4228341791) (lf 4228341791)) (lf 69826572574799) (lf 8043600158137004769310)) (node (node (lf 50029859676187) (lf 1125982378402283542) (lf 50029859676187) (lf 50029859676187)) (lf 1679437) (lf 115457138711704186634616894) (lf 9372063002007264231514)) (node (node (lf 57727649128457) (lf 1126015363751493658) (lf 57727649128457) (lf 57727649128457)) (lf 65427317907479) (lf 3326251) (lf 141300532576326))) (node (node (node (lf 42334217707533) (lf 76972793675788) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287310998) (lf 108858631045158) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 17114587343) (lf 6715326495137909162008)) (node (node (lf 46732801187861) (lf 1071938082556903444) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 9224471024023693590598) (lf 1564857) (lf 1564857)) (lf 7852433461) (lf 9372026947921477763116)) (node (node (lf 85837127663781805736230924) (lf 7453376400973216923670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100948774286038799349235726) (lf 3227907) (lf 1157559254048997388)) (node (node (lf 7315234829) (lf 137447141064740) (lf 7315234829) (lf 7315234829)) (lf 5973385289) (lf 3408193) (lf 1157560360539963508))))) (node (node (node (node (node (lf 90117) (lf 630578721601978376) (lf 90117) (lf 90117)) (node (lf 1062952877965025420) (lf 6979731492) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564384969) (lf 3293511)) (node (node (lf 95118293049483) (lf 76972793823244) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639543) (lf 1107996566926999590) (lf 8120639543) (lf 8120639543)) (lf 106390194915959185433296928) (lf 7822131139562495524888)) (node (node (lf 99516339626131) (lf 81370840088596) (lf 99516339626131) (lf 99516339626131)) (node (lf 2105533) (lf 1126010965705162826) (lf 2105533) (lf 2105533)) (lf 138554908508340) (lf 8043618181331607306286)) (node (node (lf 17044242358287) (lf 9076707893861119770646) (lf 17044242358287) (lf 17044242358287)) (lf 131406606491847) (lf 3326211) (lf 141297177133076))) (node (node (node (lf 4630814725) (lf 74773770305544) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 108858631045156) (lf 3288702993) (lf 3288702993)) (lf 121510733439179) (lf 3539291)) (node (node (lf 81605370723237347941498886) (lf 909805195020763150) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228341787) (lf 137447141310514) (lf 4228341787) (lf 4228341787)) (lf 892997) (lf 9371702679952213475356)) (node (node (lf 84023517546404981246148614) (lf 891794097059708948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1468220762757849094) (lf 136905775554745) (lf 9371909862027747311674)) (node (node (lf 1319071) (lf 135247849357338) (lf 1319071) (lf 1319071)) (lf 1728595) (lf 3408153) (lf 17247830042))) (node (node (node (lf 40133852274697) (lf 7748542312855034740744) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 1126015363751493668) (lf 64324987412501) (lf 64324987412501)) (lf 6241820749) (lf 3424633)) (node (node (lf 82209907429036952849072140) (lf 1071934784022282254) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 1107994367903711300) (lf 8389107765) (lf 8389107765)) (lf 1941613) (lf 6862945487022662680606)) (node (node (lf 84628054252200188107210772) (lf 82465922514966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1663051) (lf 2072701) (lf 9372026965513663807564)) (node (node (lf 30239724199943) (lf 115454224400410) (lf 30239724199943) (lf 30239724199943)) (lf 102762974726248130400518164) (lf 3309861) (lf 141303082745906))) (node (node (node (lf 5033287691) (lf 76969169682444) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 6979731494) (lf 30239992635415) (lf 30239992635415)) (lf 6376087583) (lf 9371648630159615164432)) (node (node (lf 5570256915) (lf 81368424071188) (lf 5570256915) (lf 5570256915)) (node (lf 8523341871) (lf 137447141605444) (lf 8523341871) (lf 8523341871)) (lf 1648386740299874350) (lf 7822320294045380313118)) (node (node (lf 50031738707987) (lf 82467935895574) (lf 50031738707987) (lf 50031738707987)) (lf 100344827939109294114897932) (lf 2105473) (lf 141303619682337)) (node (node (lf 101166882300040) (lf 1126035154961088538) (lf 101166882300040) (lf 101166882300040)) (lf 122609976631495) (lf 3195187) (lf 1157562556744679498)))) (node (node (node (node (lf 1161938600137375748) (lf 666607514057605128) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7449468967) (lf 135247849472036) (lf 7449468967) (lf 7449468967)) (lf 16711885013) (lf 3260747)) (node (node (lf 112711552966797) (lf 666610814739972110) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 130849266532390) (lf 12416639157) (lf 12416639157)) (lf 2105567) (lf 9150296712871999160344)) (node (node (lf 117108525703317) (lf 1062930883168059412) (lf 117108525703317) (lf 117108525703317)) (node (lf 2105521) (lf 1126015363751673938) (lf 2105521) (lf 2105521)) (lf 66528440148023) (lf 9298239972726016966702)) (node (node (lf 86441664234464075638292494) (lf 1107967979624923158) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 5436465229) (lf 3514795) (lf 141297311055894))) (node (node (node (lf 1543626759) (lf 1125974681820889096) (lf 1543626759) (lf 1543626759)) (node (lf 11879702697) (lf 1107994367903711268) (lf 11879702697) (lf 11879702697)) (lf 138003407855819) (lf 3514795)) (node (node (lf 113810124955787) (lf 1098956382188896270) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254873627) (lf 1071967769371164722) (lf 8254873627) (lf 8254873627)) (lf 565285) (lf 8043591149838238384156)) (node (node (lf 118207768879251) (lf 1062930883168501780) (lf 118207768879251) (lf 118207768879251)) (lf 14362984647) (lf 2056315) (lf 9298239979323086733370)) (node (node (lf 29140078370853) (lf 115454224154650) (lf 29140078370853) (lf 29140078370853)) (lf 1522266157846519826) (lf 3244315) (lf 141304022384666))) (node (node (node (lf 110512261177481) (lf 1125974681821446152) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524820) (lf 135247849914404) (lf 103366442524820) (lf 103366442524820)) (lf 8389369885) (lf 3219847)) (node (node (lf 114908697043081) (lf 7748542316153569624078) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107373) (lf 1071967769371164740) (lf 12685107373) (lf 12685107373)) (lf 68727060930605) (lf 9150341752166807830558)) (node (node (lf 101715094462601) (lf 909809593067274262) (lf 101715094462601) (lf 101715094462601)) (lf 1486237360290619402) (lf 114852675792886373586534460) (lf 9372026969911710318676)) (node (node (lf 1324087980348203014) (lf 135247849619482) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 134704470319253) (lf 3309863) (lf 141300532297796))) (node (node (node (lf 9597722763) (lf 1062926485121433612) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161687) (lf 115454224400422) (lf 65425170161687) (lf 65425170161687)) (lf 8523604047) (lf 9372026932528314974224)) (node (node (lf 14161207443) (lf 81366410887188) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1126030756914511940) (lf 17114325175) (lf 17114325175)) (lf 1153054011731607728) (lf 9372026940224896368670)) (node (node (lf 85232590957989897410068490) (lf 909809593067536406) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 8707854109071898132620) (lf 1056881) (lf 141296371826696)) (node (node (lf 163830319906826) (lf 111055640772644) (lf 163830319906826) (lf 163830319906826)) (lf 135804116164759) (lf 3326259) (lf 141303082745960)))) (node (node (node (node (lf 1409359877) (lf 675614714251886600) (lf 1409359877) (lf 1409359877)) (node (lf 104465417232526) (lf 115454224400420) (lf 104465417232526) (lf 104465417232526)) (lf 16711884953) (lf 3359055)) (node (node (lf 918828892453707914) (lf 7305586271203111387150) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622761) (lf 1126029657402867750) (lf 12416622761) (lf 12416622761)) (lf 2105561) (lf 9371783742546483036184)) (node (node (lf 954848893111279762) (lf 909808493555908628) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 5704851525) (lf 1108019656671527016) (lf 5704851525) (lf 5704851525)) (lf 139654621749462) (lf 9371864822732938641460)) (node (node (lf 999887088878010510) (lf 3355738138) (lf 999887088878010510) (lf 999887088878010510)) (lf 5436448785) (lf 3244303) (lf 1157555956185153558))) (node (node (node (lf 4764917767) (lf 909801896485994504) (lf 4764917767) (lf 4764917767)) (node (lf 32439284441139) (lf 1062960569982205988) (lf 32439284441139) (lf 32439284441139)) (lf 1126021967399051466) (lf 3309935)) (node (node (lf 927837191354310794) (lf 909805195020779534) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705696443) (lf 130849266532402) (lf 137451705696443) (lf 137451705696443)) (lf 66527500509225) (lf 9371927859933582409756)) (node (node (lf 100615985488019) (lf 9224434967738883866644) (lf 100615985488019) (lf 100615985488019)) (lf 57729259986953) (lf 69827243499579) (lf 9372080998813587701818)) (node (node (lf 3557105701) (lf 4563812378) (lf 3557105701) (lf 3557105701)) (lf 117661972979858) (lf 3375389) (lf 17247535140))) (node (node (node (lf 109962438246537) (lf 666609714020384780) (lf 109962438246537) (lf 109962438246537)) (node (lf 134153036538004) (lf 1126029657402867748) (lf 134153036538004) (lf 134153036538004)) (lf 14832853149) (lf 3391869)) (node (node (lf 1543675923) (lf 1062927584633618446) (lf 1543675923) (lf 1543675923)) (node (lf 16980091037) (lf 1062964968028782660) (lf 16980091037) (lf 16980091037)) (lf 68726792233005) (lf 7379508364282998194206)) (node (node (lf 7969822190145161576584) (lf 1071939182068531222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13758980235) (lf 69827243729007) (lf 9298239996915272777818)) (node (node (lf 57727112241189) (lf 111057654333466) (lf 57727112241189) (lf 57727112241189)) (lf 1761367) (lf 3244331) (lf 141303082745924))) (node (node (node (lf 1155085) (lf 1125976880844144652) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 134148203773990) (lf 135252682408119) (lf 135252682408119)) (lf 14967038159) (lf 6346391613663047041048)) (node (node (lf 46731190542357) (lf 909808493555646484) (lf 46731190542357) (lf 46731190542357)) (node (lf 516145) (lf 9076707920249398837318) (lf 516145) (lf 516145)) (lf 68727597867061) (lf 9372026945722454507560)) (node (node (lf 51129237069845) (lf 1098960780235669526) (lf 51129237069845) (lf 51129237069845)) (lf 43435743043599) (lf 2105585) (lf 141296639623180)) (node (node (lf 4094009381) (lf 130849265991716) (lf 4094009381) (lf 4094009381)) (lf 1777753) (lf 3391803) (lf 1157555961956515948)))) (node (node (node (node (lf 2483134469) (lf 74770146426888) (lf 2483134469) (lf 2483134469)) (node (lf 130854635823246) (lf 134148203773988) (lf 130854635823246) (lf 130854635823246)) (lf 50033349713947) (lf 3293523)) (node (node (lf 43432789811215) (lf 1062927584632979470) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 6979878962) (lf 16711622825) (lf 16711622825)) (lf 958569) (lf 9372080980121890029592)) (node (node (lf 47830836387863) (lf 1071938082557165588) (lf 47830836387863) (lf 47830836387863)) (lf 5704818693) (lf 139654554370230) (lf 9372026953419035902006)) (node (node (lf 270367) (lf 115454224138266) (lf 270367) (lf 270367)) (lf 14027448521) (lf 3211543) (lf 8657600538))) (node (node (node (lf 22541129293829) (lf 909801896486141960) (lf 22541129293829) (lf 22541129293829)) (node (lf 1378133375436873746) (lf 115455700910116) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 6241869909) (lf 3457393)) (node (node (lf 26939175854089) (lf 891790796243107854) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 945864778902454340) (lf 4094124085) (lf 4094124085)) (lf 2056431) (lf 6346436652957855711262)) (node (node (lf 963870386017198226) (lf 909809593067192342) (lf 963870386017198226) (lf 963870386017198226)) (lf 118761216090310) (lf 17114816731) (lf 9372062992111659581512)) (node (node (lf 3020201989) (lf 134148203626522) (lf 3020201989) (lf 3020201989)) (lf 46734814781461) (lf 3490077) (lf 141303082745894))) (node (node (node (lf 106507) (lf 76968230076428) (lf 106507) (lf 106507)) (node (lf 31339772796951) (lf 1126034055449444388) (lf 31339772796951) (lf 31339772796951)) (lf 14832738461) (lf 3506557)) (node (node (lf 1812127763) (lf 675621312529612820) (lf 1812127763) (lf 1812127763)) (node (lf 8523341883) (lf 129749620686916) (lf 8523341883) (lf 8523341883)) (lf 69826572574767) (lf 7379535385880762466334)) (node (node (lf 50031738724379) (lf 82467935797270) (lf 50031738724379) (lf 50031738724379)) (lf 59928551710789) (lf 115457138711701987074490430) (lf 9372063014101892137072)) (node (node (lf 89464347826477860678565896) (lf 129749620686874) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 65426780905495) (lf 3391789) (lf 1157554859894734918))) (node (node (node (lf 42334217805837) (lf 1098955282677383180) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399894) (lf 111057654333478) (lf 135252682399894) (lf 135252682399894)) (lf 14966972575) (lf 6862900447727854010392)) (node (node (lf 46732801122309) (lf 1107966880112738324) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564849) (lf 945866979402203210) (lf 1564849) (lf 1564849)) (lf 139104933028053) (lf 9372080991117006307372)) (node (node (lf 121506572181645) (lf 891795196571336726) (lf 121506572181645) (lf 121506572181645)) (lf 131405666967751) (lf 3260675) (lf 1157507577135939598)) (node (node (lf 90673421238059478307602444) (lf 4563812388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8120901717) (lf 3440961) (lf 1157562559563251828))))) (node (node (node (node (node (lf 155653) (lf 639585916293333000) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 129749620244516) (lf 1433647) (lf 1433647)) (lf 16711885015) (lf 3342663)) (node (node (lf 112710479093899) (lf 1125976880844406796) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639541) (lf 1126010965704917030) (lf 8120639541) (lf 8120639541)) (lf 1827037) (lf 7895918115857467949080)) (node (node (lf 117108525670547) (lf 1098959680723795988) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515697) (lf 8781713139655863271498) (lf 1515697) (lf 1515697)) (lf 1135043461982617780) (lf 9371783754641110941742)) (node (node (lf 34636696838159) (lf 945838392099880982) (lf 34636696838159) (lf 34636696838159)) (lf 122609439662223) (lf 3350935) (lf 1157559254585868308))) (node (node (node (lf 1006706695) (lf 1062924286098178056) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 1062958370958917668) (lf 7583703085) (lf 7583703085)) (lf 138003542139091) (lf 3318163)) (node (node (lf 81605370723245044522893318) (lf 945833992576598030) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3959840795) (lf 108858631045170) (lf 3959840795) (lf 3959840795)) (lf 892965) (lf 9371720694350722990108)) (node (node (lf 84023517546408279781031942) (lf 909808495569223700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 117661570236615) (lf 9445854497302812229816) (lf 8855419042361449857082)) (node (node (lf 1319069) (lf 137447141048346) (lf 1319069) (lf 1319069)) (lf 50033618231379) (lf 3424537) (lf 141303082745882))) (node (node (node (lf 40134926082057) (lf 909801898499457032) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 129749620686884) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 1098956382189158414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 1126008766681628740) (lf 4094009373) (lf 4094009373)) (lf 7584194637) (lf 7379454321087469649950)) (node (node (lf 84628054252200188107210760) (lf 82466727821334) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1486237360290627659) (lf 114852675792889672658419772) (lf 9372062994310682837068)) (node (node (lf 10846928735012546469894) (lf 6979878938) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 119311307530389) (lf 3211559) (lf 141303619682354))) (node (node (node (lf 221195) (lf 76970377641996) (lf 221195) (lf 221195)) (node (lf 65424633258023) (lf 129749620244518) (lf 65424633258023) (lf 65424633258023)) (lf 6376054863) (lf 9371720687753653223440)) (node (node (lf 5570453523) (lf 909808493555564564) (lf 5570453523) (lf 5570453523)) (node (lf 12819325111) (lf 1108015258624950340) (lf 12819325111) (lf 12819325111)) (lf 1144046262788145326) (lf 7896107270340352737310)) (node (node (lf 85231410240267290920763402) (lf 82470351814678) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 130305886871693) (lf 1056895) (lf 1157502079175065608)) (node (node (lf 101166882300040) (lf 3355754532) (lf 101166882300040) (lf 101166882300040)) (lf 122609976631447) (lf 3227955) (lf 141301337882706)))) (node (node (node (node (lf 1204363) (lf 666607516205088776) (lf 1204363) (lf 1204363)) (node (lf 4228243471) (lf 137447141163044) (lf 4228243471) (lf 4228243471)) (lf 14564368537) (lf 3293515)) (node (node (lf 774704907479523466) (lf 8707529813608332689422) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639145) (lf 134148204068902) (lf 12416639145) (lf 12416639145)) (lf 1810649) (lf 9297870665461944008728)) (node (node (lf 117110136316053) (lf 1107966880112853012) (lf 117110136316053) (lf 117110136316053)) (node (lf 2105505) (lf 9224435001823744327762) (lf 2105505) (lf 2105505)) (lf 69826975031351) (lf 9372026949020989390894)) (node (node (lf 86441664369572614550798358) (lf 1125982378402840598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436465225) (lf 3547567) (lf 1157533965952270358))) (node (node (node (lf 2617368583) (lf 74770146443272) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 1126008766681628708) (lf 11879686313) (lf 11879686313)) (lf 9224371956933029675210) (lf 3211631)) (node (node (lf 783713206245908618) (lf 1107963581577854990) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 94905178124558541550665754) (lf 1107996566926999602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121098345) (lf 9371756723147742019612)) (node (node (lf 100615985504407) (lf 1071938082557460500) (lf 100615985504407) (lf 100615985504407)) (lf 1646665) (lf 69827377979483) (lf 9372026955618059157562)) (node (node (lf 24741763391493) (lf 6979633178) (lf 24741763391493) (lf 24741763391493)) (lf 120410953392339) (lf 3277083) (lf 8657453092))) (node (node (node (lf 110512261243017) (lf 639588115316588556) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 137447141605412) (lf 134153036562613) (lf 134153036562613)) (lf 14832853205) (lf 3244411)) (node (node (lf 7674638256168252850316) (lf 909805197034340366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 1107996566926999620) (lf 12685107357) (lf 12685107357)) (lf 62129722466349) (lf 7379472335485979164702)) (node (node (lf 6789122479188201341064) (lf 945838390623109142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 120410416455883) (lf 139104664527069) (lf 9372081013107238862932)) (node (node (lf 1384489) (lf 137447141310490) (lf 1384489) (lf 1384489)) (lf 1098999269854716114) (lf 3326247) (lf 141300800766020))) (node (node (node (lf 13624254603) (lf 1071933684510392332) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 6979878950) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 9372080975723843518480)) (node (node (lf 115458788458643) (lf 81367216193556) (lf 115458788458643) (lf 115458788458643)) (node (lf 12819226783) (lf 1108019656671526980) (lf 12819226783) (lf 12819226783)) (lf 1153054011597390000) (lf 9372080983420424912926)) (node (node (lf 1286173) (lf 945838390623371286) (lf 1286173) (lf 1286173)) (lf 1062970472298815628) (lf 2105599) (lf 1157554855733985288)) (node (node (lf 163831125213194) (lf 115454224154660) (lf 163831125213194) (lf 163831125213194)) (lf 135804653068487) (lf 3391797) (lf 141303619682408)))) (node (node (node (node (lf 2483101701) (lf 74769206820872) (lf 2483101701) (lf 2483101701)) (node (lf 130854635831471) (lf 6979878948) (lf 130854635831471) (lf 130854635831471)) (lf 1794139) (lf 3195219)) (node (node (lf 918828892453732493) (lf 675618016410648590) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 108856349327410) (lf 12416622745) (lf 12416622745)) (lf 2105553) (lf 7600959361861928157208)) (node (node (lf 954862087250813074) (lf 945837291111743508) (lf 954862087250813074) (lf 954862087250813074)) (lf 4899512325) (lf 139654621749430) (lf 9372026952319524274228)) (node (node (lf 999903581619609750) (lf 4563697690) (lf 999903581619609750) (lf 999903581619609750)) (lf 5436416017) (lf 3293455) (lf 1157559254720086038))) (node (node (node (lf 4765048839) (lf 74773770420232) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578937106450) (lf 1071967769371164708) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 1126020867820241098) (lf 3342703)) (node (node (lf 1187857) (lf 78072305205262) (lf 1187857) (lf 1187857)) (node (lf 137451705696443) (lf 1071986461069115442) (lf 137451705696443) (lf 137451705696443)) (lf 1958125) (lf 9372026939125384740892)) (node (node (lf 118208171532435) (lf 82465788215318) (lf 118208171532435) (lf 118208171532435)) (lf 57729259970569) (lf 1702428837122097210) (lf 9371864833728054919240)) (node (node (lf 2751766533) (lf 6979731482) (lf 2751766533) (lf 2751766533)) (lf 119860996235410) (lf 3391773) (lf 10805379108))) (node (node (node (lf 109962438312073) (lf 666609715228344332) (lf 109962438312073) (lf 109962438312073)) (node (lf 1098981675520925844) (lf 1099009158747635748) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 14832804045) (lf 3416479)) (node (node (lf 1812111379) (lf 1071934784022577166) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 1071972167417741380) (lf 1564735) (lf 1564735)) (lf 1135039063399170220) (lf 8043591150937750011934)) (node (node (lf 7969822190145161560200) (lf 1098960780235407382) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 14698537163) (lf 69827243663455) (lf 9372026973210245202010)) (node (node (lf 57727112241161) (lf 1062964968028782618) (lf 57727112241161) (lf 57727112241161)) (lf 47834326425623) (lf 3260715) (lf 141303216980036))) (node (node (node (lf 24740957921293) (lf 76970377658380) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287310998) (lf 135247849619494) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 17114587351) (lf 6420178589958019465240)) (node (node (lf 46732801155093) (lf 945837291111481364) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788214909369626001440) (lf 1071965570348154950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528305913909) (lf 9372080988917983051816)) (node (node (lf 85837127663781805736280084) (lf 1107967979624628246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 61028197556239) (lf 3195139) (lf 141296640262156)) (node (node (lf 3020201997) (lf 134148203528228) (lf 3020201997) (lf 3020201997)) (lf 5973401685) (lf 3350935) (lf 1157559260491448428)))) (node (node (node (node (lf 4630618117) (lf 74771354386440) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 135247849619492) (lf 3288719405) (lf 3288719405)) (lf 67626072694811) (lf 3342675)) (node (node (lf 43433863553039) (lf 78067876003854) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 130849266237490) (lf 16711622809) (lf 16711622809)) (lf 860229) (lf 6198817663272125448220)) (node (node (lf 47832447049751) (lf 1107966880113000468) (lf 47832447049751) (lf 47832447049751)) (lf 1630279) (lf 113643749955258445950812216) (lf 9372062982216054931510)) (node (node (lf 270365) (lf 6979616794) (lf 270365) (lf 270365)) (lf 14027432081) (lf 3277079) (lf 141300532297754))) (node (node (node (lf 40133315338245) (lf 74773770567688) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 1062964968028782628) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 3482023)) (node (node (lf 44531361898505) (lf 909805195021025294) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124077) (lf 108858631045188) (lf 4094124077) (lf 4094124077)) (lf 1958091) (lf 6420223629252828135454)) (node (node (lf 963870386419851410) (lf 82470351618070) (lf 963870386419851410) (lf 963870386419851410)) (lf 972891882211819656) (lf 17114816699) (lf 9372081006510169096264)) (node (node (lf 3557072901) (lf 135247849472026) (lf 3557072901) (lf 3557072901)) (lf 64327135158293) (lf 3359007) (lf 141303753916454))) (node (node (node (lf 5033271307) (lf 76969169600524) (lf 5033271307) (lf 5033271307)) (node (lf 31339772698647) (lf 1126035154961088548) (lf 31339772698647) (lf 31339772698647)) (lf 16980353181) (lf 3359103)) (node (node (lf 3422740499) (lf 675621314945531924) (lf 3422740499) (lf 3422740499)) (node (lf 4228309039) (lf 130849266532420) (lf 4228309039) (lf 4228309039)) (lf 69826438094895) (lf 9150422816960100646942)) (node (node (lf 32437673615379) (lf 891795194289373206) (lf 32437673615379) (lf 32437673615379)) (lf 42336231399437) (lf 140204578889967) (lf 9372081028500401651824)) (node (node (lf 12349472937) (lf 130849266532378) (lf 12349472937) (lf 12349472937)) (lf 119311441748167) (lf 3440941) (lf 1157540566511796298))) (node (node (node (lf 86321394720907) (lf 1125976880844259340) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 1062960569982205990) (lf 1515577) (lf 1515577)) (lf 17114587295) (lf 7379409281792660979736)) (node (node (lf 86321931657363) (lf 1125981278890655764) (lf 86321931657363) (lf 86321931657363)) (node (lf 2105535) (lf 1062960569982451786) (lf 2105535) (lf 2105535)) (lf 138555110105300) (lf 8855256906177794457646)) (node (node (lf 990895282853224596) (lf 909809595080851478) (lf 990895282853224596) (lf 990895282853224596)) (lf 114912858267791) (lf 3285391) (lf 141296773840910)) (node (node (lf 103365905588364) (lf 108856349179940) (lf 103365905588364) (lf 103365905588364)) (lf 8120901705) (lf 3473729) (lf 1157562559697469558))))) (node (node (node (node (node (lf 155655) (lf 639585917232857096) (lf 155655) (lf 155655)) (node (lf 4228243495) (lf 130849266090020) (lf 4228243495) (lf 4228243495)) (lf 14564384921) (lf 3195211)) (node (node (lf 112711552835723) (lf 7453376395475658784780) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 115455700910118) (lf 8120639529) (lf 8120639529)) (lf 1827033) (lf 8043492068447412797464)) (node (node (lf 117110136283283) (lf 81368424267796) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515681) (lf 9224444004624952574026) (lf 1515681) (lf 1515681)) (lf 2023543) (lf 9298077843139431333934)) (node (node (lf 52231030431759) (lf 1062931982680129558) (lf 52231030431759) (lf 52231030431759)) (lf 131405532684431) (lf 3416479) (lf 141297310711830))) (node (node (node (lf 2617319431) (lf 1071931485487136776) (lf 2617319431) (lf 2617319431)) (node (lf 3288670225) (lf 1071965570347876388) (lf 3288670225) (lf 3288670225)) (lf 122610245066955) (lf 3375457)) (node (node (lf 87420906365067) (lf 78072305188878) (lf 87420906365067) (lf 87420906365067)) (node (lf 8254873651) (lf 111057654333490) (lf 8254873651) (lf 8254873651)) (lf 958533) (lf 9371729701549977747484)) (node (node (lf 87421443301523) (lf 8707773011286746021908) (lf 87421443301523) (lf 87421443301523)) (lf 13826064583) (lf 1153058410315055288) (lf 9150566947541339553850)) (node (node (lf 1319065) (lf 4563714074) (lf 1319065) (lf 1319065)) (lf 1522263958689046546) (lf 3490073) (lf 141303619682330))) (node (node (node (lf 92919001391241) (lf 945830695518486536) (lf 92919001391241) (lf 92919001391241)) (node (lf 93089501971846011145191444) (lf 130849266532388) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389369933) (lf 3506553)) (node (node (lf 82209907429036952849055752) (lf 1125977980356034574) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 945866977925742660) (lf 8389107757) (lf 8389107757)) (lf 7584194605) (lf 7527028273677414498334)) (node (node (lf 84628054252200188107194376) (lf 82467935780886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1486230763086635018) (lf 114852675792889672658288700) (lf 9372081008709192351820)) (node (node (lf 1324083581899038726) (lf 129749620391962) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 134705007206611) (lf 3227943) (lf 141303753916466))) (node (node (node (lf 5033385995) (lf 909804095509135372) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258007) (lf 108856349327398) (lf 65424633258007) (lf 65424633258007)) (lf 8523604055) (lf 9371783738148436525072)) (node (node (lf 10134659219) (lf 81370839990292) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 1099009158747635780) (lf 12819325087) (lf 12819325087)) (lf 62129856946281) (lf 9150485867354883948574)) (node (node (lf 85232590831888008332066826) (lf 1071939182068645910) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1062970472298815690) (lf 1056893) (lf 141296371531784)) (node (node (lf 3959808045) (lf 4563714084) (lf 3959808045) (lf 3959808045)) (lf 135804116164807) (lf 3277107) (lf 1157560358258262098)))) (node (node (node (node (lf 1196170) (lf 666607518621007880) (lf 1196170) (lf 1196170)) (node (lf 7449468943) (lf 108856349327396) (lf 7449468943) (lf 7449468943)) (lf 16711885001) (lf 3342667)) (node (node (lf 918820095555379338) (lf 675618011847245838) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639129) (lf 137447141605414) (lf 12416639129) (lf 12416639129)) (lf 1810641) (lf 9371657641756916432920)) (node (node (lf 117110136348821) (lf 1125981278890770452) (lf 117110136348821) (lf 117110136348821)) (node (lf 9445588753034933305504) (lf 1071986461069115496) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136905775308983) (lf 9372080992216517935150)) (node (node (lf 86441664369572614550765582) (lf 9224434968838395494422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965263) (lf 3383707) (lf 1157536164975558678))) (node (node (node (lf 4764852231) (lf 74771354402824) (lf 4764852231) (lf 4764852231)) (node (lf 11879653521) (lf 945866977925742628) (lf 11879653521) (lf 11879653521)) (lf 999920078253867210) (lf 3244399)) (node (node (lf 927828394321764490) (lf 1125977980355772430) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12752224443) (lf 115455700910130) (lf 12752224443) (lf 12752224443)) (lf 66528037642313) (lf 9371783744745506291740)) (node (node (lf 118208171548823) (lf 1125981278891212820) (lf 118208171548823) (lf 118208171548823)) (lf 57729259987013) (lf 69827377979451) (lf 9298276008120105762874)) (node (node (lf 3020234789) (lf 129749620146202) (lf 3020234789) (lf 3020234789)) (lf 120410819158163) (lf 3293467) (lf 10805084196))) (node (node (node (lf 92369178460297) (lf 639588117464072204) (lf 92369178460297) (lf 92369178460297)) (node (lf 1098981675520925844) (lf 1071986461069115428) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 14832853197) (lf 3277179)) (node (node (lf 7674638256168252833928) (lf 945833994053369870) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 1126010965704917060) (lf 12685058221) (lf 12685058221)) (lf 8389501005) (lf 7379481342685233922078)) (node (node (lf 7969714099905612644488) (lf 82470351699990) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 113813212455051) (lf 9445872513900345000124) (lf 9372026971011221946454)) (node (node (lf 31338833174565) (lf 108858631045146) (lf 31338833174565) (lf 31338833174565)) (lf 9003002018649834406036) (lf 3424553) (lf 10805379140))) (node (node (node (lf 13624270987) (lf 1098955282677268492) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 129749620391974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070927) (lf 5829873772398985314328)) (node (node (lf 1220629) (lf 81368424153108) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1126035154961088580) (lf 17114325151) (lf 17114325151)) (lf 2007157) (lf 9371846801737359360040)) (node (node (lf 15944730714125) (lf 82470351962134) (lf 15944730714125) (lf 15944730714125)) (lf 1695823) (lf 2105597) (lf 1157506477490077708)) (node (node (lf 163831125229578) (lf 6979633188) (lf 163831125229578) (lf 163831125229578)) (lf 135804116066455) (lf 3424565) (lf 141303753916520)))) (node (node (node (node (lf 4630585349) (lf 74770146344968) (lf 4630585349) (lf 4630585349)) (node (lf 130853696299150) (lf 129749620391972) (lf 130853696299150) (lf 130853696299150)) (lf 52232909905947) (lf 3227987)) (node (node (lf 1171471) (lf 78067741704206) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 111055641018418) (lf 16711622837) (lf 16711622837)) (lf 9445732885817342951584) (lf 9371864807339775852568)) (node (node (lf 1237015) (lf 81370840334356) (lf 1237015) (lf 1237015)) (lf 5704884293) (lf 1144050661371592886) (lf 9372080995515052818484)) (node (node (lf 999903581619609742) (lf 108856349065242) (lf 999903581619609742) (lf 999903581619609742)) (lf 7583965201) (lf 3408145) (lf 1157560354231730198))) (node (node (node (lf 1122313) (lf 1071931485487251464) (lf 1122313) (lf 1122313)) (node (lf 1378131176279400466) (lf 1107996566926999588) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 1126021967331868874) (lf 3375473)) (node (node (lf 26939175854093) (lf 1062927584633077774) (lf 26939175854093) (lf 26939175854093)) (node (lf 16778756283) (lf 1126035154961088562) (lf 16778756283) (lf 16778756283)) (lf 2056429) (lf 9372062967922403770396)) (node (node (lf 819742003801809042) (lf 82465922433046) (lf 819742003801809042) (lf 819742003801809042)) (lf 114912455614601) (lf 1702429936633724986) (lf 9371927884122838220872)) (node (node (lf 29140078338053) (lf 129749620244506) (lf 29140078338053) (lf 29140078338053)) (lf 119861130453138) (lf 3440925) (lf 17247830052))) (node (node (node (lf 1138699) (lf 9002677717688710758412) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 1108016358136594468) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3441021)) (node (node (lf 3422724115) (lf 1125977980356329486) (lf 3422724115) (lf 3422724115)) (node (lf 4228341815) (lf 1108000964973576260) (lf 4228341815) (lf 4228341815)) (lf 1957999) (lf 6863008537417445982238)) (node (node (lf 32437673631771) (lf 1107967979624366102) (lf 32437673631771) (lf 32437673631771)) (lf 981897982156300426) (lf 69827243663423) (lf 9298276025712291807322)) (node (node (lf 57727112224777) (lf 1071972167417741338) (lf 57727112224777) (lf 57727112224777)) (lf 65426781003799) (lf 3309867) (lf 141304022384708))) (node (node (node (lf 42333143965709) (lf 76972793577484) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252279746710) (lf 137447141310502) (lf 135252279746710) (lf 135252279746710)) (lf 14967038111) (lf 6641539518842936737816)) (node (node (lf 46731190509573) (lf 81370840072212) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 9224444002425929318470) (lf 1564861) (lf 1564861)) (lf 68727329169461) (lf 9371864818334892130348)) (node (node (lf 85837127663781805736280076) (lf 1125982378402545686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 61028197523471) (lf 3219847) (lf 1157554856002420748)) (node (node (lf 7315234853) (lf 135247849373732) (lf 7315234853) (lf 7315234853)) (lf 8120901719) (lf 3375425) (lf 1157560360003092588)))) (node (node (node (node (lf 2483200005) (lf 909801896485879816) (lf 2483200005) (lf 2483200005)) (node (lf 3288719377) (lf 137447141310500) (lf 3288719377) (lf 3288719377)) (lf 67626072629275) (lf 3391829)) (node (node (lf 43433863667727) (lf 78068681310222) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124059) (lf 134148203774002) (lf 4094124059) (lf 4094124059)) (lf 860197) (lf 6641539521041959993372)) (node (node (lf 84022336846697872777953286) (lf 1125981278890917908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1468216364308684806) (lf 113643749955258445145505848) (lf 9371864826031473524794)) (node (node (lf 270361) (lf 129749620129818) (lf 270361) (lf 270361)) (lf 16174948553) (lf 3293463) (lf 141300800765978))) (node (node (node (lf 40134925950981) (lf 1107960283043233800) (lf 40134925950981) (lf 40134925950981)) (node (lf 29140480991253) (lf 1071972167417741348) (lf 29140480991253) (lf 29140480991253)) (lf 8389369947) (lf 3252619)) (node (node (lf 82208726765350394861289480) (lf 945833992576860174) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074925) (lf 1062958370958917700) (lf 4094074925) (lf 4094074925)) (lf 2056395) (lf 6641584558137745408030)) (node (node (lf 1253401) (lf 1062931982679490582) (lf 1253401) (lf 1253401)) (lf 972891882211819656) (lf 16846119099) (lf 9371900864724097204300)) (node (node (lf 10773132750418941878276) (lf 108856349327386) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 102762089264516544363790356) (lf 3408159) (lf 141300532297778))) (node (node (node (lf 1812062219) (lf 1125976880844062732) (lf 1812062219) (lf 1812062219)) (node (lf 34638307680295) (lf 4563812390) (lf 34638307680295) (lf 34638307680295)) (lf 1826911) (lf 3383707)) (node (node (lf 5570224147) (lf 81366276587540) (lf 5570224147) (lf 5570224147)) (node (lf 4228309023) (lf 134148204068932) (lf 4228309023) (lf 4228309023)) (lf 1648386740367253550) (lf 9371783745845017919518)) (node (node (lf 50029859659795) (lf 909809593067290646) (lf 50029859659795) (lf 50029859659795)) (lf 59928551710733) (lf 9445881521099733975230) (lf 9372081032898448162936)) (node (node (lf 11812544648) (lf 137447141605402) (lf 11812544648) (lf 11812544648)) (lf 119311441748119) (lf 3457325) (lf 141300801011786))) (node (node (node (lf 95117487743115) (lf 891789696731480076) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655861) (lf 1071967769371164710) (lf 3825655861) (lf 3825655861)) (lf 778329) (lf 7526983234382605828120)) (node (node (lf 99516071190675) (lf 81368424169492) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548473) (lf 1071967769371410506) (lf 1548473) (lf 1548473)) (lf 138555110105268) (lf 9371765740242601426990)) (node (node (lf 990895282853224588) (lf 8707773012386257649686) (lf 990895282853224588) (lf 990895282853224588)) (lf 131405532717255) (lf 3293443) (lf 141296773939214)) (node (node (lf 129754989985965) (lf 111055640870948) (lf 129754989985965) (lf 129754989985965)) (lf 8120901657) (lf 3211591) (lf 630578717038575624))))))
set_option maxRecDepth 524288 in
private def p17914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4400b8013034202f405d803b007a07140a681910cde027416881a50ce2025c081810f0d0608ac339827f061e08c43448153022a19fc22d82d502fd045622184cd02290b56042800e82a700dc01c803d022e00ec338866f05a2005400b822b0ce60af40a9427f8ade15c42b9868d0d161a2422282c709e20fec26583c303f6188432285dc84570b4411687b2813b00dc00a8011002e004c0d080bd017600ec01c803d030607140a681910ce219bc33b82d5013a2dcc0d2817d061e116c22e822d0cfe1a3433982c303cd02760c18039006e005400b8013034202f405d803b007a07140a681910ce22dcc04e41e7888e134c08ac1fb06c617843158610813b068405d80390306071401b80150022005c00980bd007600f40a681910cee0b5433781a50cfa19c408b80b5061e08b4118822b0ce61a2433a82bf0ad6027434081e7022a05fc21c845708b61174341867f0d1a13dc26981fb0a9605ee2ef863d0cb104560d2817b0229079e2b582bf000a000c000845f08f211cc347868505c6136c13f811f0b3615dc2d481e702c909fe13f850d05ea156c1f9c5f70cbe197208ac39b0cee125c1f98403081e1024342868b022a1a0c142800d01d213d41ec809108761a1c1a6842e85ab004c00a8005000600042b1856d0ade15c4347868d0d160b0c2798285049217b42c385f905ea0b6c1708165023e16a4123c64b0b35064601b8015002e004c0d080bd017600ec01c803d030607140a68117012e068c0c8819305da121c244847b048e1a4404e869485a7290c20d8a38848f00dc1a0420d857609fc11982f516f2091a0a6c117012e069c0a68b6907e6121c2468493081a1044209840703261b1437286e30dce1a842b481090da613d4142820d07b2110c22286e10dd20b4c187817f05aa022c36682bf04920bd45bcc5ed0caa17e21ecc5690786187c2c386290c82120c1ec851c841b08b411586cd0cea0afc12485ed0b0e17e410682f496ef05ac5bac6170b5718fc2d547b38f661ebc1874b73860207925b8c22d059e07f25b7c67105f6079236dc1a716d2124c18745ef82f209242db86450bdd07160e28017002a279a367c1a7029919ee0d1819082a70abc36781910cf6054c36d46c38d860a6433d46cf8346069c33d42e585ca0aba33ac6cf02a619d25b6c5ad16d718c42ea4153834e10440a94b69834e054a55dc373157516462c8864b0c0d2d9e30486168c9b02942ed86008afb0b242be463b814a17f62e385db8c7e164a2e2c5ff0aee181c1a3455b8aca156a2bec56708960bd40bc85f90caa16d2273c2f50c7618f42fe4481800a000c0b585ad0afa182c1a544418c2e09a631f864c84bb139c30641c5838a00ec1048003000211240f541c5807600e40c18209038a09a412e8263017606840098011058a11040bc85b50b0e17e417a80150f59112637e85d08883060c01c8001007608240e2826304ba09a416280150022068405d81f102da02d400b84810882112417a85f90b0e176c0fd81c70b8a15dc303860d093221e4046806d152d07160028001038a047c5b2c5c90b3b18c42ce4b6386160bf425e821496932d2418f4b618c4a180a5afc34b16bb139c0f74b5b80c208240f74b4381aa00642ec800b0dfe16aa2ecc0d5168516162c285d896b3175c5abc00b0aff16042bf4b558696139c5974b538e020c7a5a8c5cd06462d3e2c2860484f312ec13c4b4d8c9616423f7c7ef03952d2e1f4813c9693180c31285ca968f0eac19186158bfe192c30a46098c7e18225a2c26504752d0e0b781688e3712b438d4b4189e613c459ac239166a0ea230dc6250c352cfe3188618967b00d40e44b3b841607aa59cc3ab04762cd630d86250bd11fe6016821103950ebe1d7800e8fe707243f7c5c50aee178c11d47db963e178a3eac2630f2d1f363bb835d0fa51f1612082388f7f15c42b783cb09f91e9631885e68f3b0d2438cc00b0c121bfe31f85788dfb2c7c0e3460d80d20d22273c5d709b3189430644a180ce0d2a13cc56f0ada12dc25f8b370a821f34248848b085e105417e830b042a12843d287f300ce082c13c834b0c1a16042eb8b35054a1f0a13cc5730ada0c2417e836f06e21f6c273832b0fee0fa43c8827904da1bf426c86fe8e170dc41a5870786461c06595860689431f3417e830b042a128425187d489cf15c42b683e70a251286248848b085e10542b8856d092a082c59c85770b8a17fc3168b3b0a2a1284273879d06ce1f2c1ad87bf054a1c02273c03506e2072c27184e10646139c28687ee89431244245842f167a15b42b88515082a15bc38383ad09fa15cc3fc84a10f4e1fb43ca87c509ce09b415287188e0f082c59c85770c5a01a42b7849509220cac1b7834b09c218342c085d703d61c2c26583670e0d2cf624a848b01d60fa4195813d071202ac0074b3b84162ce42bb85c506120bf412b81cb04e615c42b6851307d60f9c5934b3980d2174430381eb06921c2e2b9856f099a134c38547cd8fc2128c3e64b3785fa0c0c15747f98fee12843fc4b3596361fca599c06b001d2cc659081ee965f01940f74b2d8bae07ba595c64b0bfd174e31f85d296530fa41db4b27806200d43c64b2584162c6c591c1cb1643174458fc64b0b892c761b883228f27082c3c94b1b80ca082c0f74b1981c60eaa58bc03503952c56185830903b9) (ReplayFast.packedGroup 6 0x5643be441389860db21f9c06f001d0f66083800e877f0b7c17a4179859205e21d2c0e907650cf62b9856d067a12bc223433d8ae615b41ec8738852b0a54313433580d60592168c58d0c450a6631b82958cbe16f2087c10f041b15bc2b884fc821f083419a829b0796012c24a849309160cf414c83f1021e0b4414a8255096a12e4183810716660e24195433d8ae215b428a4299841a0cd414c814901ce04dc025830d067a0c1c5998164867b114c14a43358ae215b418482fd04e209cc1f78512841b1254249833b04190b9e2e487a5046d0b560a480e702750b462b985710ada0efa106c04b05320b4416a807504190b462b9856f09aa09540868107060e014403f800e8533012c2b985710ada1254249849109160c2c1848413067a118416887390e760b9c25b84b903ca1efc377842d09620a6439b42e78926125419e83a506160c240f283f285a30b4419a82e688c3104c2498495067a15cc2b8856d06160c243b387cb0fa20ccc39c873b0962079437743a58ae615bc2b6873d09921ce203ac5730ade15b403a83a50eb9117e20c826a88bb107413542958f861fdc18482fd0529104e025849509260d04209843907e6114e2b7856d08a6132426682d50df5114e2b9856f0ada1d7416a807487e7125424983410ae615c42b683f30fd61d6c39c844789661bca21cc30b06120792209c5730ae215bc24a848b06160c0c26a8255096a12e40fe832709fa0e240838b3287e7125424983410ae215b43f587d30eda0cd439d83d989621bba084c5710ade042c0848504879b15bc2b685710ebe15cc3ae849509260d0439e84af00861daa1dfc3bf09921d6c285874e877f15c42b7856d0ebe142c3a843a5899a1bea03ac5730ada01d2173c3310fb1054e2b985710ada1d6c34c86f30e7212cc022876a821f1f1c3ea87bc80eb132426986f88097054c16a81530ada15c43a2856f0e8e15cc3a18491061a0c2c18483030dee132c3f584af09621cd437881e5006e012c33480750d6205fc2b9856d0e8619a41cb81530ade1d1c37b84cb0ec20b1c112856300e6024408780c700da165c17385870ca61512187c19d0bdd0a563dd827304ca0a6a0a9c5710ada1d142b987430ade0c0c17e84d502a60c3c25b8b710de20ac425882950e3d0c3e2b7856d0ae21d143a3871304aa13cc25b84b905ce1fea183c56f0ae60b8c26a41538ade15cc261856d0ae21d143a387430ac61244186830300e60c3c01b810f02a61c4c161828504aa1fb43b184af09621cd4378804b009a19a434b8229072e0ffc06385970b32161c2c486530b4a152c0a3844b01de05f435842558ae215bc27f415380e615bc1878037021e130c2b6857109220c341818255096e12e427e830702a61ac212ac30906060932087c5710ada1d142b7874706120c0c27784f309e21c4c39f825501de043c08686b10d2e067422582c902f20ffc144814706c716d432a85a2861f15cc2b8856d0e8a1d0c185830903ca1bc425884b709720b9c3f843078ada15bc3a385630922122c18182fd033a112c164854b0cb6162c2dd8177056a10cc38f815b0e810b9e295856d0ade1d1c248848b06060bf415a84330e3e14c43a042e386160c0c0fe42d586160c0c0ff407582da07c42658075012a1dda168c2d10ed103d607a80f30d590b463b3832f0ed50afe257829c857708a41cb84e885370a6c14ec7b709561f4214dc56d0ae21c742b9871a85331fc43ef84190fc90a563e082a70fe10a4e1b484d484ff056c29887aa84fb0c0c17e8279056509ae153824981ca2ce2118c3ab0457002c30c86310af508363f581e7893a1f4a0e2c5cd169e0c820d2c2630fdd064e2b68479092d0646173819682cb0bf424581968207120c08183c282a7043c0be414f834a05f20a6c4c306cd04862ff8320822b15cc27640398072005c00a8994820b0fcc17a409d8346064a01dc2a7047500e608b803d007200ec05d80bd0342025c0098017002a001400180010306071404e82f905fe0c1c33d814f0cde19c4149828d053619dc33c868b0ad206440b285a90aee166c090810502fa10e422984570d0e1a0c2308114820b068405e80bb007600e401e8183038a027404b811705f219ec0a7867105361a2c00080050006005400982930cee0a3433c8569032205942d485770b3604841fb83d30d8619f4337830905fe09f40a6815309de13d427986830d1a115c20481050a9e14e41db83cc83230b5c106414d834202f405d803b007200f40c181c5013a025c08b82f90cf6053c338829b0d160a4c33b866f060e0bfc13e8013002e00140018001057e0b0c15d86730d1a05940a6845d0b5219fc0bf85770106166c09083f703221a0c27a844307b10646082800e829f0c1c17f827d022e004c00b8015006e00140018001052a0a64147829d0d3a1b1436086bf0d9610440a7810b0d9213d41fd8153057e0aec35d8165029a16a436385770886166c1ec812082a715a412485ed0b0e17e432082f504d614720a6c1a508b6022c0bf409d806e005400b8013034202f405d803b007200f40c181c5029a06445b7809c822b0fd41d28483077e040e31486550c3d02760c18039006e005400880170026068405e80bb007600f40e2814d032219bc0d28671013a0b44081817d08b61174115867f0d1a19cc16381e68207060c01c8037002a)) (q (ReplayFast.packedGroup 6 0x3f603f8493061a0c240a8879501fa043a094c493061a0c24095810102a102de2b9856d09260c241798227016e1bcc0c7804d0dd604bc5b440bb8ada15cc2b8875b01ea0ff439c83f70e9e11fc2d180f10d320a142fc85bf0ade1d74164819d00fe158c3b8812f02621bac14d82df05ea063c11380bb0de601343b240f58ada15cc2b8875b0b4603c434c82850ade1d7427986410b2e06742b18493061a0c2428e852101ea03bc0aa8151006e042c0078129009219ac0a98135018d054e03f814387260d3c025413580fe15cc2b6830b0606088c0fe86f88093011c024833c82530c34184856d0ae615c43ad85a301e21a6424980f501de0544142856f0eba13cc2b186410a3a17e42df82c9033a01fc24a830b02de04cc3a7812f02621bac14d82df03120bd404b80b7025104ce31485bf0ade15b42b9875d0896067403f85710eb6158c24a830d0616142c14d812d0dd611a4241818b012e02e4094c0cd0cd5042e2b685710ae6042c3ad40f58ada15c42b9875b050a15bc3ae84f30ac6190429085a301e21a6411e80f504aa1e12085c12b02521d3c285829a81eb03d42b7856d0ae61d742b8875b09e608f403f810b0f2a1414087810101f9042e2b6857300fe1254186830b0292039c067866b00ee012c07ec34f001d03d62b685710ae61d6c142856f0eba13cc164844b00fe0c2c184876f0ee20c3c0a4876503ca075c37940f1850a06741ff80f1028503061f38274817f0c24181824a81070c3419a407f8ae615b42b8875b017e01fc00780830dd604cc09a829b0e9e145c28587a90f7a1f1c13c827d0ffa0aa439640838ade15b42b9875d060602fc03f800f09220c34073817d0d6a0b24041869901ea13bc08b85710eb60a241ff819f0ac60c2c18482fd0182161c2d185f90c820514290851d006e141c0f182730de60a6c0ec83be818315bc2b685730eba0c0c05f807f001e124418680e702fa1ad4164844b01061a6407a84ef01d6067c0398563091616d432981770a8e056429584310ea901fe2b9856f0ada0c3418582fd00d6042c10981650e1a1bac04c866b010201fc02584d500ea03043dd40f58ade15b42b9875d0ae21d6c2498491061a0c2418180e701d6093c1e7817d0e2a1d2c07a84f30f0902fe04180bf0ada15cc34c85730ada122c186830905fa065407e410b8ade15b42b9875d0922122c18182fd00d601b43bf8279056a10cc3c0872d0a621d5207ec6eb023209c414d40bf817e1e242b9856d01821dec07e870d0f260e1c27240fd86160bf410a84b516c61e3c3c8849509221e2c1b3835b009503062b9856d06160bf404b80c0817f1e242b9856d06160bf405f877b0183084c08540bf8f121e345938083017e081407e80970ada15c42b9875b01061a6414483ff033e01cc01b80c9028a19ac02780510b4a07341968589038e16642e580c10b020e44301831e817f15b42b980830e1a03f404b856d0ae215cc3ad80830d320a241ff819f00e600dc06481450cd6169410f85890b3202fa085c2090e1904260cf8147018e169432285988187067c32186470b12162c2cc85fb0b4e030c17a8185028503f624a849306160c240f1833f02a5020e039810901fa15cc2b6856f0eba158c24a8491001e042c035806d010603bc35a819d08960b240bc85bb0b16196c09381ff0a96053408741278ade15b42b9875d0ae21d6c27884f30e96043438a40fd822e15cc2b6856f0eba15c43ad856301a2049c07e812b025203ac37586b50e9e0a6c28b83f70a160a0c16f87a90fce1f1c0ac815716821cb428e827d0c9209bc2c685f08217042408b80730ae615b4186830305fa003c035806d0106059435a86eb02160abc14d81310e9e11a40cc856f0ada15cc3ae82c9089606742b1830305fa05dc2d985bb0b1e162c2de865b031a151c16c852b05870ad439642af8ade15b42b9875d0592112c0ce85630922122c16f82af02ee16cc2dd858f0b1616f432d818d0a8e118c29584330ea90abe2b6857306060bf40cc41ff8ada15cc18681650dd60c0c17e87a70333055c0c3c2af0e59042e2b685730ade1d742b8875b06120c0c27784f3049e1c52084c30b06120c0c17e81090db503f6248830d060603f40be40838ade15b42b9875d0ae21d6c248830d06060214041817d0096135408786f90216134c3a584f10fe904260398109001e0c34184849302a203bc2b7856d0ae61d742b8875b0ac6124424582fd01d2040407f80fd032a1d2c38a85050d6a1bac22284f105861d8c0bc87a70b7605642c587550cb610c4295854682130c34184849302a203bc2b7856d0ae61d742b8875b09160bf403581990dd6061c35a810b02120214041874b0096135437c84f109a61fd20c3c19b00e615bc2b685730eba15c43ad85630606112c16481790b6a161c2fc81ff0df2061c379828704420bd416f82d905360b9439641878ada15c42b9875b009a011c39c866b0446061a0ffc56f0ada15cc3ae844b033601cc0bc85b50b0e165c035803706160c0c17e807f010e19ac0258393018e087c3868219096a07fa0c3c5730ada15bc3ae844b072a158c1fe819d0c52120c234874f0bf2165c16484930612031c06180370086061c34c82f516d20a0c098829a869f15cc2b6849509220c34185830306d20d44037834f0eaa03340bf81650e9219ac35a86eb0136) (ReplayFast.packedGroup 6 0x2a2021c56d00ea1ca42488303061a05fc03d80470926122c18482fd019e1eac06280430f3e10643d080bb02a206543c386930dbe046408d829b01821c8a062c49509220312067c0970ada15bc39982c908961ca4277831d0082158c245830d05fa056436f81950176033c3f485470836105c32887e30b1e0e043098721071e0de2067c4950922107c20e87dd018b0e041ab84b906d902ee0758b2880eb02ec155807480f715bc2b686b90d661abc29880bb00eb0a943e44047808e01bc03d8074817b16342e040bb8f560a9c3cc40b98ada1ca436f81590f3e1e8420c87aa80eb011c03784910ae615bc24a829300de1254248836b009601d43e687e0808f1244181830d02fe125418580cd05c601c41a985730ade012c26a8075008d02de2b7856d0d72158c248848b0a96151421f852b08661aca03fc4e709d101ee24a849106d20c2c1818307040501262b680490d4d01e615581ec809315bc2b6870f0e1209fc38240478ada0c2c18187770402011c331807b0cc9011e03b80790d49010e24a849106d2043a020c5730ada1244186830300fe01040bf86b4808301fc2b7856d0ae61d742b8875b092a0c34185830906060bf40218117008e033c36d866b0d32012402580770eca0504020876f0de6043c3bc84f30e2a2dc426a80750eed012624a807f016e0122023c0b700fe1254248804706d2012a023c19d0ade15b42b9875d08960b2405e804702ee01fc185830300f61be4100807f06b20c1a023c56d0ae600dc05c874b008e1a642b7875d08960b2405e85710eb60ffc14480bb01de124c24880c509de0f42062c5bb0b16196c2da85870c8215b42b980470d3215bc3ae844b059215c43ad83ff0512158c29084990a9502ee0ce80ba808f02f405b8043022e15bc2b685730eba0b24225819d00fe158c24a849309220c3418583090606054409380ef02ea16ec2c5865b0a96130c1018046817b02dc02181170ae615b4248848b061a0bf40ca86eb02ae056439687550a7e10ca05cc0b70086045c2b7856d0ae61d74164844b0ae21d6c2b184930922122c186830905fa13c41fd80bd032a1bac0ac8755086610bc29583a30a8e195c2c48621078203bc07980b8817b15b42b885730eb60fec2b7875d09e202dc02181170592112c0ce807f0ac612542498491061a0c2405e869902a203bc0ba85b70b7616242c586210cb60f0c2a583690096043c1b08778817b0fec0ce828901e602ee0a3836302e902e60a88698816f010c08b85730ada122c18682fd032a1bac05b875502b202e425f87aa817315bc2b685730eba0c0c17e852b0a620b0a05bc043022e15bc2b685730eba0b24225819d00fe158c24a849309220c3418480b701721a640a880ef024e05d43d385bb021e162c32d84130a9502e605b856d0ae60bf42458043022e0c340ca86eb0ade1d742b8875b0922046c08c874f053602e43a583ad097e10c205cc28907fe0b24225819d0ac60c2417e84f101e605d42da80b904e902de2b6857305fa122c0218117061a06543758157016e1cb205cc5870a0e190428e40b786060bf425f82b481531254024c49106d1010e2b9856d0ade1d742b8875b0592010c2c386530896158c02484c30a9613c43a585490a5613bc2da819d0926124418182fd07a203bc158817505561cb2024c07f092a12441b685730ada15bc3ae85710eb60c24181804909de13cc38a80a901de093a054c56d0ae615bc3ae80430b0e012c2da844b033a01fc185830302f201ec10086f8809315bc2b685730eba012c16480430b0e194c2258563099e152a023c36b00ea012a021c56d0ae6067403f85710eb61254249830d0616168c023869907fe0a240a28037019e19ac02183410e71011e2b68573016e1c542b8856f09260c34184804702a2049c08684fd0f29011e320807f0ada15c42b9875b0ac61254186830b01761d3c1fb80a90cd6033c0248149008e1bcc14387750f06147c0b78132815315b42b885730eb602ec3a783f7016e1c5431485bf0ade1d74225819d00fe158c07880a905e20a1c14186f30536031409681490dd611a4241818f017a02e43b240a98c8215b42b980b70e2a15c43ad80bb0e9e0fdc07885f90ade1d74164819d0ac60c0c17e82f50152049c28e850b053604b437582d9030d02a62fc819d0ade15b42b9875d0592158c32080f105ea18a4184856d0ae215cc3ad83f70ac60c0c054800f0216093c277851c815315b42b885730eb60fdc2b7875d0896067403f856301521bac2348143090502a62b9856d09160c34096829b05ae0b74396870d01520642062c30d0612124c0aa80370ada15c42b9875b07ee18a42cb856f0eba112c0ce8563009a1ce41ca8483018a11a404b81650dd503c62b9856d06120c0c11386f30496052421c40bb8ada15cc2fc856f0eba0b240ce807f0ae21d6c2b18495061a0c2c09781310dd60a6c14182df05ea02ec0a480cf0cd6089c21c86f2817715b42b980b70e2a16fc0ce807f0ae21d6c24a8493061a0c2c1848155017619ac0668049012e1e0c3ba816f031102ee03f85730ada089c11186f316e21be205bc5f90b7e168c2b7856d0ae61d74164819d00fe15c43ad8563092a0c3418584f3050a03c434c80f508fe0fdc1fd83fd0e9e1d2c39c812901fa04bc09886eb05360b7c17a818f012e033433580b70175))) (q (q (ReplayFast.packedGroup 6 0xdd41a5439586ea0e4e1a5859101490e4620f8536871f18741d3438780c2002a1bcc477013906a60928323035218121b6c55d0a250dae24e88f686d3098c06e836381e20722160c50f05810616202818486c303ac1f583b2857311d4175851102e90ac61f7832a8083010415842b78082125a129c2b705ee0ae2128c25305fe09421afc02f063d0d4e13180310fdd0d4613485d303da134c29a4089855607ba020c04101121fac25187d0869f03741318236812b053c04a4345883e0aac061429d80c2028a143cb2b063d043e14380a481130104044410980d22d74190410783a6071a020c041053902de0348b5e8087039459a4041808212dc05b40418a5612e4084810f0082010c08384ad069d010e2b985710ade010c296872b095a1cba020c52b021e12e4084834500810d3e2b8856f0eae14bc3934345895a15c42b6875900861cc219fc18301490cf60e982f2866b084401681c6864301a41a3430f86de0d12186c05b03d50c2e014830286131134219430785da05f2181c0bf063d09f6070827c85fb0dc41a3427d854a09f2178c1010c12174c0348375041e0bc40f542fb96b207b217ac26701ba08ea179c03103910bc61a384cd09c10b8e152814685bb005c40c407b80d201ec26284d109c207ac2c2863485a31e9409642c7858e005c00988ee858f2074010880a8587036c00542c1852205fa13dc1ed028b051411c427784f60be413b42bf81c20a945a242bb804223b2026c46300990ad607483c907690ace20a83d3076d0ac62128429092d0abe00f88fe853729ac10488be852b0dc42e28b1c85270d2c144cb670751084e20d8212850f04842eb428584560e9a03dc06900f50a0e24c8a1484ff09b401881ca80f70d1c03d860f098e16140f54135826a27ba13ec265028d09e6104802d039509d659181ea84e300d4190426f8292015212ec023002a20ba12ac20903d5093e01783730e0e0d1a113c02516ad08965ab85e9046d088e01983208433126410c421f9022005c4a3421b81ca27ea10cc4a50946285210bc34b042b0f4c1b7832a84270d2c5b381fe840303940348200841b04d454484a314d902e605c819483fb00bc0fe420386be0d1a100c41b054a0d2c11d81d90c1d07fe20d8b1883fb0dcc191404d83360132023c19d008d079e0ce857c82f306740bc41e58aca15620f1c5670a95002e2fa800a83b317d42f541c58bea16c20d4c5f50b41069e31285ae834b18942cf41a38c7a177a0ccc6550be5065e31885ac8017160c00541958aea002a0c6c19b0319063e0cd818e80ef06a403b41918ad60aea0c5c1a3032906262b984ea82ab069c0aa4151834e05420c3c5710a5106162b8852682ff15c4292417d8346065a0bbc56d0ac105d62b6855e82cb0bd42fd86450b9d054e11d814503d9053624f84a515f9051e11d81ef028b2dac2f34143870e0caa0a0c06b0192024209ac49f093227c2099c34b16ce0eaa098c49d093e126450b412f842e0bec10d408380be020a024c035009104b62bd800a825710741d44129883a0eaa093c63b0395048631285948237107458c41198af2002a089c6310c9d043e17e830305690436191810b96561742084c491091610ca083c5730ade01043a9852f0e49031e0638600820318fc31740ff8e320d2a07ec0590bb103d6033841f069503ce0e580f1801615fc2e540cf85520692045c035011503363008553018f18fc31784e2818b07d40f640c380d22d52060c323017f002c2ff864b0ae902e63258120816f12743eb40a98aa6138a04dc60709c60266325862c81172d440e540438a6614c402140898932079a043c35f03f2021612e81ec8107036c0c1802b0103029400586ff0b2501ee270834709b218ca03bc3a1019901d62418295031d01360c6842105a21702025c0e907960ed2024c1c50391010e2b7856d0ae21d7c020804309622c5437a404380861fb425487b6808715b42b780490e2e010c05f4049847a0952021c56f0ada012402185710ebe010424a849306760afc39e404985c6043c07784ef0ade15b42b8875f00820c3424582fd00e6021c044808b0cda1ae41148397001e039c0ca86ed00961d3428083fb01fe1a6c14480488097039c074804b0a0e01041cb822901de15bc2b685710ebe158c08381010e2e1a6c14282c107fe030c28e4049821200dc1e64043821e010c039856f0ada0124006806d0106021404080770df601d402681f70f6d01d62b7856d0dda1ae4248848b06060bf402687eb0f46083425b815707960acc21880b8809b15bc2b686b90ae21d7c0878041092a1244245830b06120c0c17e84b1095e1bd439e81e5009a0d9c08984b707960acc2188075017101de27780410ae215b42b1830b061201dc35b86a50cc6089416384cb03420e5c05b86530b0e165c31c80c7057600dc25881e50d4501de08780ef09de158c24a8491033a0b240a68046809715bc2b685710ebe124c245830905fa0fc413a87510536142c08e8796809315c42b7820d07b213fa023c44b02f2152c32d862b0b75010e59b8491008e15c42b7848b0086012421883af09f901260218491008e15c42b7848b097e13f41d7842e8087010c2b7856d0a81010e2488303061a05fc2b6849506160bf403d80750e52010c06681650cce1b7c0ac87730efa01dc04d809900961c84024821906fe) (ReplayFast.packedGroup 6 0x127422d892e8993008400e80030946034418d84a7093a263422dc2a9083a04ac1e786170ace011c2d581688187070c0108355094612fc25d8533096e116c07382b106de0a94061445b894612744c3444188320a9c05b4355893a11020e1c4ab0a16151c1588355094603442a481c309720e04586853f11a1070e25183550a8e0fbc158836f0a16152422d84c901a2070c24e851c838703d4307858503851336105834489931274585445b81a213244ec84b9096a133429082a700d2082c0f781470ba2095c04c845a8a93142c25184b7093a2c222a2c4a714b5142e2a382b101ce0d5425180d10a96142c25c8381093a15142a483bb14a604ac30e83fd11a51526499853f111915164f0853f1135142e1aa85470a960ac41b780e7093a15142a484b50a9e0eec2858b03055204ac30b85d316362bfa2a7c92501a2106c250860f0b0a070c47e454986de128c2a484a3125515161b7849d0a9e277c2a289d28a9f23a4472854f0832183c2a1454f8b0a034447481c311c9152e158836f01ce12fc25d84b7093a14c425182a5018615262858afc8187249c498841b0416030a2a3c49d129d14fe01682a700c2147a26dc0ef01d9070e0ec8069054e002c11d81c303dd0dfe24e89da86ab14cc24e853f09b627b415884a30a8e0dfc1c084b906aa2a4c54888b704a604bc152820f083a1c0a2a3c36f0a8e142c53d454781ce240a26dc53f05620dbc29984a3135e26ac26d89b10a8a12e44d445458832078430b86090a8701a41a5453f893a258229cc243008514ce25184b7093a2a22298c4a313b5022603280888a5f017c01581830a5e04b2239c06108e5140602f802b0306140409642eb85d6144a297c59d024914b647d80e712ad063e2ad818f017b02f433044fd88320a9c1874417897a105a187c0d1047609242f483d309b20c3c1954445888a24d214bc41f0691061628184fd052e061211ec543047a140a294c031054a098c59240f38062098c079452780ca2c6c0188b588a4b0fbc0a1438583a600b41c24473805a11ca290c94101d6275a28fcb5916b514764be80eb15f50ff601683fc8a33098c112451783060a940874515856e01041e383b08a230f9c195438581e20cd21bec38506fa0ada1f6c3ed070a0caa243c4870475143e20d861d0c1e07fc1e9832b06de1282285c41b09422d9c0f0447396ae11ca282c0c9011d14060cb816a87c30a9458d433987c20ce419444ff84c61fe21dac20b0fdd0bae28c82eb076913de0ea81c689eb1c041a4441380ce104a279ca0101d62512278c96501d62aba277c291030d13b655780e9121113ae4cd80eb126913a650980eb128d139e1ac814089a3134407580e911b9138649280e712f9136e49b80e711c1134e0928161047513464c280e71251133e15381ee899b2744075893a888f0194223415b80ca056a220c4411279132e26580e901ce2532265c8d901d623d2264c9d501d624fa263ca3d01d62542262c8f301ce252a05fc033017e0542261cb53068d12ce011801d10cd12c647980e9145d12be24b8864892b007424a41f983f207b2256c47b0315125e00d801911dd116e22d851a892b0084428449380b2002a23ac1510c2a0e9a0adc15b054a11d203bc04f00ee0152248c23f10ad123e1a787db0679123654c80e90905122e4ca801f11c5121e0b581a70bd11216017864d063d0f6e1ed82670351120e4fd801f120d0aee01182ba88ff008c01088ea88f300cc1bb820f0306043a23ac5d703d911ce2eb825488d3176c0524461939a0a94551433d84c60cf222dc55109c5114e1548128889723dc073894e888f0a940f6444581ce237a220c0e711cd10fe4b280e7121110e650181d513c910de4c480e71259105e20b8952886b0eec405441781ce23e2208c02906620c7a01cc41b00ce00e20a7c14f009d0e7600a801f10190c8e1ea803306450bb6176818a82a30f54111414f8d9e0544208805281230234048845b029d0d9e1ea8033168d056e019841682b30e741b3415782b2055c34f815b0da9055e0b0815682b31aa438881590da110c60708238885f11c404e442d81ae08e2209c41b06910e9e06f83a6858700c4161440585562c6a1a7c241069d0b0e03382c287bf0f7c1d9438f8836019c3ce422b847614dc12b85510a35010e154841d0085068606f803307aa0fc41c7403984560ea2012c025007101fe0d0807e821f0184087436980620da20d4c033035109f6032827c85930194209412981c604a2127c063049d011e1648046810b01a404243d981ce003a0f0c0d907b1077e0f0830503bd0e5e01a81c682f3112c0bc42c1880a0b02114c437090a10d203fc229072e01fa215c06708360fea0abc1570d5510861f383b6882f03745ab4413841609f21a0c3f7068109560308254880310340aa43ff841e13821fec05f01c2002a1fdc0e504610fc6032800a8427019c109403980c60dd41a583f10c0e00e45a680a287270dd4108839287ef0ca41cd832a859f0b3c125410f821e07ba094c129083a2dda043c05b010d0fc6012837501fd0f661dd83a8879f0ea42208534879b0f54131824887930b4411d412b81c604aa1e1c40908020ca21c4c485091e0e221d3c3d5074d0d061a0832887830bbc23e817c82eb11e417581748527106414943bf87320e221dac47902ed0ebe21583b6875b)) (q (ReplayFast.packedGroup 6 0x1c621d2c3cb074914361538ac488fb11c40be418b88fa062a0f2c50d03c916ae1b8820b016d09d603482748b53038406a88ec8b4f005c00e87fe876b106407282a705260ea430b85d304d20ed40f745a5881e0e6c147459f8b3e282221cc43903a2075c53145a3893e20d2236c1d310690a86536849f13cd02f6150846d054a0a9c0c680bd03c90dee1bd828e8b43255c24f898a861b07d400d8b59061904ee09d817c8b3f129c4fd4245848a214a2cec5d7034e05a22cdc0e5047115be2b789e68b33166443e82a510bd166615582a710b9165e432835b10cd165650b835d1465164e016827f030618ea0aac139027a10340aa41cb8062072c20bcb6502490d2e1ba8417069515960738149027114560168209021d0e5e5a8839686fb159428a42b78aca0df2020c5650081064e2b28192851f159415b4155851e05522c8c20b0b19163e153858c8acf0dc407a45658aca159a2c6cb571659080e152847880bb0174101458b86ea15fa2c4c0d50042002a2b5c56b16b509f6104827c89870dc4261435985a208e2024c1cd065a0122042c359010915ae59082788acf1ebc24f87ce8acb12ac24e87b48a03036c28041fb81ba07ea2a4c003000209d229cc61b09b2034410bc2170755101e20a804a8313101c20683b2822b062425a81148a430aac153899282770ba409d809c80db01b400741678836059a225c2e90895146603683d8828b0a940a2844689bf038c5ab41c78416071a256c2a50bae17a42238497837208e2249c2bf00ca0b421dec3bd0a7111d602f80db0a9110fe21f844f889e106c20e8ace889f2b6420f8ac6887f27344e1841913810b4e16989a5133610644cc42d385a6107c20e8a2e869b113c1a68432882f181c054c099015102b605684ad01610c2e199830a869301741ae83488727060405240bf81be02fa144c0e3051101fe2b5807e8627018c1c940478ace011a124c01d092d08762b5856509bd03b610e80e501d90876189821d004612744f782630a52291c12484bd14610fee24e8868879f005c0118367893a208a1a9c4a314490c4e10e82c58046078a142c209028d09ae1048352843b08742b84261893a2a3a12dc49d116908f624e8a78843b039422241fb806214620f4c0171055079e1c0832a833f099413c4043893a010c0cf4179893a2a9a0b8c4ab0a8d05460168892808714840a883bb0956010c24e8a23004203442b88035007228c2021c4bf00850546255841702a205c42964151893a05c44d6817901a2098c0a880bf0b9617a40f48b1682f305e40b8c0d101da079a05fc17100660f5405f828483cf1484021849d097629e457a85291549068e0e68b3c833f12ac4ce411f8336067c08f4043893a12ac021899c834310641b8836682a32d8430d815106260e9a0bcc521093a273a021c043095615da076c0ed02e30c6c18a847481db01940d080bf862602fa021c0d1047a010c076849d087e129c25184ab077605c2076c2ab00ca107406883a3022e0f5401980ed023603bc30b861d0b56174c13483f1079e05a459780790a6a008c10e82c502f216e40d184a303f5010e06884ab03ce105c1dd80430486096a0f3c1e70479096e251817082e705cc09641e780ca0aa420e80d10746045c1ea803301da2c6413583fb01de185c12d8261003a16ac2e9826902d22cbc03c8535043a079a1e7c01d092508f6255852103c71274511417b877205ce3d28113047208f429a407980ca01e20b8c065083a04ac1558617079e16ac2e980fd02d202240f6817302e208740f1817b03f514861d185208b0f172c19a4583894e12ac5044581894e26ea2bfc41b094115d624e893c8ae712742558a028a5b12744da45218956030c262c49d1405117e1688b4487af127454340c38956104c1eb8571018612ac22f84dd098a14842f482be8a430eec251861b0ae604ac2ba44c584ca092222fc3bb094629444d182a5096a12dc52b8a5d0a422c6a1ebc4ab07ad112e1468272888b019415283c8882f127422543d78ae2030c251841704c611141eb845f08ba131412484b90ae913162b88263094614a41248a4f097a28ca22fc5710186111420b83d704c6128c068899f096e26941aa845f134212f44cc4445882e098c4d185290492295c25e8a36882f111429682a5057e09942f282490ba6131458d84168afb12ac2bdc49d149515e610780888aef12745264575946612dc51c45738776128c30d812b097212fc5294571895615be24e89ee8adb03c43fc456996ea03f22b1c49d1515158613287f8870f00b41c341e983d208ea290c5210bad157e24e8a7a8ab712744d6424988360a9410082150491156624e8a488aa31274453454f893a28c22a5c06700be232a2a4c18302d5030e06184fd8956104e24e8a3a861f12ac4cd40c3818612e424e84ab0a65030e28585490632127425580c309fa0c3a144c41b0512104a27ec4b7096a27bc1318529146a13f452c430f8956128c1528a3313e2106c131830e8a931274255850b0186034403282a5079227ba299c4a31489148630d812a879300c413183c88a3b083c0f7450b8956137624e899c89970d740fa808486ab00c41318354899301a415383c888b712744e943b589ba14da1aac2a70769070e24e89de8187070c01180210996070c010801d0006128c068835501861324073831b094e) (q (ReplayFast.packedGroup 6 0x1274523457b8af6287232fc5511141197607080650cb70a942c84659897a22a232bc4bd10d919562538a288ca70f4c0c085648ca3285424d8a1a8c9f12e431e464d894a2b4a325c4ab0c71190624f86408c93127c54d4647893e25ba1cec0230739075e011801503ad191624e88788c871294572464189562a6a31fc4a3121518f6255863b893e129456d4639893e230231bc49f15b918c603284df0b96071a317c4ab09522312308c0230036220a22dc01b08b5179e0e9808c8b0f00c44b4456d804e20e229dc97b0a76224a0d7c02d08e606bc046455d8046123229dc05f0709144e24f8aae89bb127c2558ad088ef12ac24f8abc88e32af454a8ac1091e25a222dc4ab10fd11560e882270b0d114624f88ce869708441a5419981d606621cbc04b072e0e92093c265024d10ce034840d841603ca1cbc3d30bcd0ab625582ac83d707c410281ea8567030415980fe856b109415a430f841601a42c7417d861e270a03bc077026e0b5423b817c860b06cc11242e98a160442156c49f13890a3626e899484e70f4c16a424d87d20ab2088c9c5093e2652058c02d0c21029e25189b680fb0ddc108839680ef02c4137822f0519013e2b2814907b20b54174804f049a09cc0538111060a01f403b440b88e21592204c45b13810dee016856c855b03ac15680ba86db14ec289432788a210ca055c3ef0562169c0558564818f2c741b880c6851f0a3c1bd8337064d08c62ae836d08160c8210ac21504610146206840900a10e661cc84548c5b127c56445bf89562a7a2dec0d70a3708fc1ac44ef837606f42de446f89562a5a09cc13b02710cce01a8333169211ba1f2c20f0b190e8603481ee8643144c277851a827b0fbc09e4301855208e20c9c39b03250bbe107820b11650b660758b4a84f30bbc289422d80820ec20b7c16f00f102be03780af07420c9a04ac301045a025213ac1f704a90226155808916da11d20ccc28f00820f941db4127805a018c104827504f215ac09382bd0b960b6426c8b570a860c84231843d031a01342df80e5033104ce07281328a3b129c28e45c1893a22520ebc49f107907562e081d50522075c536462b81c601942c6462995c6127c50f4627893e251a230c4610c4b0aac15389b284d70a9c06e826a8c47188c00d80111039188e43280151001188603080651131187e0308065112d0b06011801710410a460e881d482ff0b04148817f0651126624c89c68c3327fc4cc8a2f01da252a30ac49b12e5184e1e983ae8c23018c5ab417d829202c402a822f014e077417c817c85730994152828482eb0ae40ba832a821b00bc1bb810d07bd17f613282a70ad5072e0c181ca867f084427f85fd067d0cee1ea8124811f0bdc19d408d80c2082437e8194810b023404781f1010918161ba820f016d180e019832f060517fe0148035103111ee15580a8867f017c015833e813b0de404e847b065517ee10785178056145a2fcc01b109d17d613185f48bef174c1ef44cf80d2133a201c5f7080622c22fbc209041e29c22d3c3ef056215940a4847b0275045618081148b270bbc28d43b580d20ed2186c05b0619124e070849281e70374079444581b6111203cc06500f114be02f8592872b018c1ca409b86ea026a1a5c063069512be06d852e871f038c1c7403981c600e211ac0e10469059e0338166852f019c14b435581ba0d52189c02d062508de072823681df03bc25742f781d20bda170c0230b4d079617081e483d701a40f544d381c2134a243c0e1090d0f2606e83c8846b0a9411a45f584ce29d227bc043153511be01384f6869b11bc1a6459d80ca0384152859d165d17ce07082a50b1912be00f8021095d0a3614681dc8807082c46143a188060e8414745f18956230a2f7c20b11390e5e01a83968ad312ac41e42458a662852111c5690446091443145ed94ae12ac57445eb841627ba2f3c4150e15178610c8a648bbf0194072803509be12b2142c0610509177602083b68bb327dc2558a748b9f262424f8952828b03840a245cd917a010c46545c592c612744b245c183aa20f40e9882e8b2708442c945698446090c120885081530f7c10780a90ba111fe20e8569025501e603c82ab0b391126014833106e20c0a157c961093a256a004c47f055e279a003c009000e082c59881c684ab082412a802d089115662ac80e101ba25022acc96701b626e2176c265039102c60a48050815f02bc17680b0844f0054113452792aa251412188d883ab207450a81d513cd124655e849f141d0e0e06d85268587156450d422390de124443d41a181be06820acc32f0445016602c8b4281270034046815901250676161860e826f052409b4167833a066c0b3437b87060dea22ac455051d0b8e002800304c60b8a18dc2a5016d0a2618c831b051116f600280030b770a9c13d41cb84da072a2dcc021002e127440745b792fe12644be409b81360eb603183ac8b6b06041e9813c8b670f9c226c3b7055b0ecc19583f708de11341e1828e83330664156417f881e05fa28ec49d15190f7e030851c878b0dcc1af42f7878a0f7a145c3770217042c1af424d851609cc17b824c8347095c0d1433b8292015402783a1067516c62d8898307d22bca2d8c3e707d625e2233cabb117d0bbe19583f70325062e177818a83cb119c0f245af893e273a2d6c32100d2) (ReplayFast.packedGroup 6 0xba217bc2f713cd0c6e2518a52861b28640548a1c85ff128c4f842fd89562baa17bc4a914e5055603380e302a90b8e24e8a0e85a312dc0984231808627ea0f5c4ab0461053e2558ae0815b0b4411a40918192053c17c82ff015a07ac04842b99666215215acb3311050a6e1c982e8844b12ac25b863a815702ac00741fb9242030c48a41ed803e03fa0e8caa909462a5a0e4c369036607ea0e0c02700d22d5c2eb85cb03a207d40e081c903d9022e1b8820b0115072611981c8838307d40dfcb57044a170c18681c1037d0a3e01a82fd09860a54303832d07a62c7c0d1427596ae12b2137c50f004e002a118c96f07b2245a0ebc20904ca06ec2a441a9893e19e20d1c26f03460b52024c04905d1041e25485be809301240d480e9097e075c1188023003e244c44580e9020d08c60758307093e2254294823083af01240d483a3097e1574339846f03ae127c25d8ab2846312ec46a41a98636114400f8023097e01240d4823104ea0a3c19f84bb15a90a3e24f84d084eb127c20d806704ea098c0c182a5090d09d633d801f097610da118c451004601242468451097e01240d4867b0462074c25d84b704ea2ad2118c451097e01240d4867b004612ec56e41d781a2019c016800b0c1e162c1c283750422020c27841a98352008c54b85cd00462b1c33f801f03ae098c27f85c90f4a06f411b41d7893e13820d4c46f0cea0344239802d00be196a0afc3710afd0556005860f0afd0126024864a82430dc4159407d919a127445e407781760fa421483b30272055420082f908f9012603b804903ad01de03e807706e6058203bc4bf00ee0384237407f893e15a203ec07701c2012414d84bf00fe074418e807d08ee093425d8558814b2a7424e8ab280ff12ec03f80e1106e0384236807c80ff0384419407d80be00b41088375066a172c09084d9014a057c1d64077860e01f425d807680fb01242d1407780be115424f8ab28093017c14d864100fe0f741478023056a0dcc024807706e6038403e818304c60cfc0d483d307660e9415c823115ba123c57342b995c2123c576407d92de074c15c83d300fa12ec4b842b992de0e9430a407786e60b8c3234049809201dc2f38181065a100c24242b58536190403f83dd051e008c15a827d01c200b415c8183067e0bdc25d85b315d10bde1318471157a0e9419e83d3082d0ae64b485b312e90ad615a80e10b4e052417b8199091204e41f582b915850e6e2548972851f01fc32080e100be00b414d828f0536190403f83dd00be03840168195163e139428a839b095612ec56e833d12e10e6e070805f07820e6a28ac5a708ed1396016856105da12940e984bb089b12dc5874305832a2c7c132830505d90f7603f864107ba007c0118107805a082415283a10ba22c7c083891685c70384171433f86ea0cfa1eec3070c810f6611f81fa8783017c070802d032a2c7c1fe860f09fe0eb429d841508410e6e0168195163e0e1427f898a860f038402f802d0a3d0a3e1b982b283e7260419e8afe80ff190425f807f004607cc070851483e701fc011864101c20a6c25f8ab9054a0ae414282630b62113203fc54b0c820384016829b097e01fc0f94077856a0bdc1ec804900ee06641e0839b073e122418384e483e7017c070802d032a2c7c15a86770b4e11341e983dd07c60f9c0f9828f0c6a26022a5c641097e16d433e80e1005a01fe03f84bb0a9516d625f85b50cfb008c00f89128b6b1904070829b097e19dc22682b9088a16c218ec179152d023e24f84bf0cf1012618e856507b204dc04783d300ee095c024416180be00b40b045a781760fa40a48467085204ea233c3e90ac90f6e24f892282c308240b180810b1a058407f4393837606f40a2429b85360c6e22880230c710b8e0c183da85370c6c2288015000212fc2da829b1086082415283a10ba22c7c0838846853716d418d8451003e008c25f800500060004563829b122a0ae415282e315ae0a141d0896d04ae17442d38137169a119c1c945b5863611440118a988637114425f831b0cf909560dd81b504a90c6e2da868106e6106c104831a8d0316d401180050a2b0a94142825704c625ac28a867f89762b2a2dac023152e19ec2da467d8976114401184bf0cfa19fc00a801f00462a5c5658ab91076244c29485a712d519f622880230cfa19fe33d86368cfb008c00284bf152e0ae4566467b8b16181c58f81b50669179e03b83d882c708240b18b4d014a05740af80b682c71744303816316b516d625d8a9c88e712ec239454b8bce2bfa289c2570b691146289867b08a1058e0b185428a2712fc33d854b005a08242f985128cf7192c25b805f005a137c2e584a500be00b410481070be62ac228fc2a50a3d19e62558ac88cef00b42f38af08ceb127c4664635870a2a9c2b08b0088e7127c57f4387893e2bc2185c49f15bd0b7e4788021141d07ce13184ae839f030c007408d80220c2a03fc47306ee07dc105802d00c211cc0408387011a06541c2837b03e60b7c31a81cf169a0ffc03f829c8ce712ac45c408180c200b4104808087cb01841f2453382622912141c283093a14ca338c547128d19be24982c9004e209a336c94f09362552335c8ab0cd3126c453451586ee04342da851485070a0c50b4667914200744264665942e00744354663943a007443846619432))))) (q (q (q (ReplayFast.packedGroup 6 0x2842024c4bf0092014e1d1802500a60ba4041805f01a203ac03b802b16ae172c0f9822513fe13fc4f54077844a252a029c2250962008450840519596128c58240498b66024c25f802500a20fa405d8429084a0ba409c81890332014c03b83a50092023c4ff4049809228dc33789ea8093012453d849b1501014e1f4804f02960cdc065832500a60efc04a81dc80a3009425f8051010722cc02488a280a3024c25f82e9004a020c0b083d3076e1054280805f01b600ac5ab85cb03060914028812f03be07cc17786bd054a10e44194083929601244af40518766017c012818301b600ac5ab81190b96176c0f982ef010602841b780b5064a014419b85dc83e729fc55581f31469058606d84af02c22a0c1338a60812712fc012826d012608945088279802e207a136c4bf004a0ba40e58225146a27fc129c2c9146d072e4f5802314d105861128a35146e252c10881ca81eb25f424e896a811302241744025804a03d40b085b3008f03a4077402581ea011c0b08343012609e416382790686011c07a8093049a058407484210976094c14b8415041209b400282cb002e009454e42cb906e205c0c1831284f30d0c02380f5012609340b084bb04f2089410f427985360ba40928225067e064e50c8017104d024e1f383390b660ca41fb832b097603a425b8041045a0e240c9827907a2164c27d854105ca0b3416580928487090c4fa424191d6090448240f582c203d417382bb05ce03d42418160803323fc00c887485db0d6c011802111b10b9e0b0804705d203d4004822505ce0bb445042e785ce008413e88fa85cf09f4173435b928e007c46d42e7943a007c48e424586f210bc1db40f5808e03d425d816105ce0c6c027835b0046282c4f28a07048a25121adc9fb0092297a18dc89f004622e2173c0f5008e12ec0b0804f06360b9c11282e9115a0b24454431b82c20ba418d80230092100c4ad8a7106ea145a18dc31b055e09f44ab431b86360cfc13e8a56863727cc16cc3750bf509764f3801b10e903d60b0825d0535011e0b0804707ce16cc195836f01d200141d182e905b2123407a8a1f003e247a16cc0050046008415d80f511f90b1e2dc88310026241a0d3c39d058d011e02382d9034e058402782ed1142007c44542ed8046008444442d9834e0a6c0b042d5893a240a0f7c9cd0bfa272a0d3c161008e0bb416a804f05d2069c15d8482834f08240028003054a051c0f782570bae0b640d3818102d6105405d40ef849203bc1708854809f03ac1f4804e85ab03ac1f48009009f119c16a83a50896013a176c16104bb0ba4092825d02ff05fc01180171035097612e827d143a005441f425d8046005c13e882882ff27ec00a8830824b09740bf4047824a011c20b42979172005c403407389b20a5a023c161024a0b741748073000a000c17688a1113e22bc45680210552107c17a85e90bca069c26c826902d20a5c29a835b0cd2011a176c12502c2008c1c988b885cf227401188b085bb199c01185f885370a6c402802310110a6e00a8017114109b6409801712c5094e416801714bd075e2ad89a6824b058409281d7128a008c4b14247800a000413281b5037a0b9c17641d7853619c2092c12502c2075c1298a07141a091c505425380462a745508aa3048f0dd423d82e883af04940b0829b03ae29641ba85fb05d1075e00182e903060aa420f81750902099c1ba8a5682ff0b744f34089883e0222092c161024a05fc0eb825513f5075e0eb826b143d075e13581d715dd05fe092827702c2008c0bf8a0d141609b41748253013a060c15586d682ff008c25a826b063505d60c182a908a90496224816108da049425a817504ce190c50e4175800a05fc50f82a702ea00ea0bfc003003e0ba42308183090e105420f804b123d04960b08005024a28745778aed054e1f140bac5e9034e0ba420f8474824b099c0b0800500020ba4129809d08c2060c17a86d70bc605d40bf82470dbe1b74284812488db0584011827713f227dc1538267013a0ba412981830dad115620f8486882f1704448437b894e1274589434b81c224e2183c36f01e907ae54f849b153505860f5822502c2197a122c3750a5e0ba20b0c3c1048a07ac11282e9060e281c1ba8160848b12ec0f540d381a623b20f5c4490696091416183e7074a09341e0806308a207ac20b849d06f6251a0f5c063093e07aa228c4b50433086431e8532848b0914224c573153610de24f89fa848b09141a5c64b0cbd09161e0834b0489101e06b88d886f70374131837b14310d2e24f849d143e17f450e424580c60b0c1e0824d048a0d2c5238407129d0d2e12683c109560d2c5704407842203ca1a5c063005a0c1406e80d712e225dc46d84070695091625a8245096a093403183c1094a2c44016830501ba17f44c74417929e29341aa8a4685870c2c161849b094e2852185c4a909560c2a1cdc66d09560e6a083c1070b3d1006317866a872b083c1ca422b92c6036c4d94113893a189a07ac41f01ea0aa430587a5022608aa1eec49d093e228212dc25b11610f66531849d14bd0f062b882a0873f15c424f8a6c845f0a9c3024095845e025213cc3e704f102ae07380aa86ff0dfc4e34115873e0452170c0230929066e1708622826f039c09b416781c6059a03ac19b00e90e1603285f2867b005c224433581c2) (ReplayFast.packedGroup 6 0x384033862908c2117429b8453168a097c131846b031d032e05280cb0a1e16142b884ab093a0f8452340cb814a0a94287858503b2111c2cd811303720f844f3409d893a2aba049c317071d00962248093016a019c00a80e10186027420d80ed004a032c154850f038a07640b5823b0302095c09e8170819703b420d8067095627e44ac88af015600b447e81e10b121872012c0b50126027406584ab0cbe0a240338571004a15f2065c093016a12ac4fc8a5d04fa22ba04ec0e100ce005425582d313da229452180cf005a253413e8a41056202ac1b788f5004203fa049c015016a08a42278449022a038c0338093143e22844f382a9019e251c04e8a1d056202ac287836f11de07641fe829301f610b204ec2a901c62d140ec850e8127045404e809301c6143c0e28629055211d432382b107de0c1a04ec639022a038c033850f038a076404e8629055201740b5823b047e060412b8137123a032c47f409d813a09dc32385f503061b6208ac067002a2b6450988bf153229ac070802d01962b5c067896d056202ac1b781ed1229033e033826302e9032e12380248177104c50940b5896e0862052c0a5002a13f2052c01515a2127c509405d81c20c02028c023003a2182024cb33033500561268014808328641648a1c802b005402483e706520fb4288814300820bac2d2840f03ce16cc074805c8083012400a84b707ce079c0208409028607442db80510a5202d2020c01500920f9c19481430a22010405282eb081e0d02052c3e706520d041e1840f06da0ec2020c049002a16cc074851107ce079c194814307da0ce415b804105d60176260805d064202ec0c3405d8a460f1c2a683b10a060d3412582cf022a1352020c049002a0ce41f383f707da0df4190853d0316005402485b3001a144419c82b707ce0fdc116845707da0e64282806906fa010425b80e906de079c174825101de055c11180a5044a01740ce852680bb01742ca8346814b00541f3833907da0fdc1be84b70b6603a405285e0815f129c255886e814f0c2c3284047808e003a052c241047e090a024c4510196171406580a50196033c02481eb06f6029c0328580814f082c018827f0b96029c0578b56827301a40328408815f00541d18021003a1914599849d09d9029e06d852c8093033c06580af014e04e44de8aa1155a2adc20280490bae008c01084d902c2243209cc20b04fe171c2e9813902f2082c13f85c70ba6172c26c8069074205dc296803101b610145ab8021121d05de00a80e900962ccc20a83490b3104e62308b1b1365029e105822514160894057827f0b962c7c4fd89ff09b20894018801500d212dc09c80a701b60654010863e82c3005409cc0e900962ccc20a834910c5033e1ec80cb8196033c2e7412f804e0c3a067c0cb0b420abc16480ce8197032c09785ed015e052c01881610272044c24e89dd125a0084249411382262b720b0c225029b2864251849d0899052e2b18a7081eb147417b40cb81ea032c2ec852906aa278a065c0cb0a520d540e189cc8197075c152820d05ea179413484b900e2032c2a9839081eb0f0429484b701e904e602583cb074a06141f18326815f0054037838103ce0f8c0578423078e0d5c22c8184825f0c2c3304113893e286207ac0f50a62271207ac49d093103ce089896f0956253a067c5751271032e1308a7681770be40bb402581c20aa401240b594d2128c53e40a1943e00744394025805a117a00ac015004a028425e80828143009400a84bd096a0532047c4ab0c6d013e2bb8a1e80930aac1c1401588920054024804f011e196452c89f30142254c07585b30bfa295a050c26b0cb1023e32f808f014202d406580d101d6151c108802d0175032e10880cb0b6617f44d140cb805a038415487ef04ca01b42d986630a7d02ee13187ef0552142a05ac0a1094612e44f840a18746279c0168211016a034407480eb09d2265405d80a0816b16cc4ca827d143902561548994811f287c4fc8211012a03a407588fd134a2564010808e812b16cc4d2827d14b9013e024804f012a17c407580e905fa12ac538891b139225c400f80a0812b17c425580948143017c15483c8812b272453885b304fa2ba2027c64b009e03ac0748049012a12ac06880b5014102ee24580cf05d902d6108802d01a211843f7826312720bb403e40a1934e256c00488ff00be0aa4015851a812b03ac07484ab14ee25dc4e6891f0422017c00f80f2809f013c325409387ba2302027c4ab01260054024804e811f017c079404f812a16cc0078461011e015c1ef85d70baa1e9402780e103de269a027c53f044e08e4417895b047e013c47f409580da095412e4093809212ac049407d81c201f2049ca770b66273413e8aee811f00ac06e846107c901f615283e4802b0124012801501a203a407582e9063a03d403e808f13d609ac51c408f8056017c33e8195025a2c7c3d2808f05520f2411c823f1201023e54284ff160d00560128015146a27fc4f585b304a60ba200ac02508de009404780150cea00942558a69005a16cc00782e9159a015c0708304802b008c00a867d12d620ec055804e811f0124012808f095603745678a690a7e22f2047c1cb00462b2c1aa8ace80a70a9c1f24049897e014c02440718abe29a2024c00f009201c2041c54f142101de25988810036)) (q (ReplayFast.packedGroup 6 0x1de0b38077041e029a05cc069115e283452e89f902c6049a014c021057600a447e40af93f6287c45082a7061a067c30240a79036282c066841080ef035c014c2a702b9001e50680d711f90006001803700522ccc0348077000e000403480a70241001e03b8b3300d20dc44a38033000e0aca000c00101de00741cb80ae814f00cc2a3407785d201dc0708944807b00f41cb858301ba0e6a01ec03d01ba101a03ec94713f6287c1aa89e680c3251c06e89fa807b034c4a24029807a000c034803700522ccc03e806113ca218c01a801d06ba0484147813280c32ccc17482a5014e01844fb86630279029e16484a3096e27c203ecb33007a000c1b882e900fa283426689e480fb0ba41b8807d068a12742f5407d8142057a030c19d082a12742d589ee805300f4001803705d201a4030881b00520cf40998397020d018603480e1067a0d9a01ec003006e00140008069001e01ac003c0ef072e029a002c9fb05d204f44f34003800e153c0308007007a12fc1f980050006000403e8377041e151c0548521021a043c23c811d028e264a054c9a50406283203ec88f115e0c6c1aa889c80a70d54224403d80c2001c01b83f3031e187c0298175075e0f4c03e8077007a02e419788a680fb251449a807d111d014e290805300ee0f942a84053928a24d444780e100a501de06d80dd1325018600380610002005c01080a9103e01dc4798b3305d2228c08582a513fd02a601b83f3003a0f3c03680ef05ba218c42d813b054a21c4054810d0c26028209ec0350cb90186030854f000d018609e83f3006e01b40c58061027605940b084bf02e904ee0a483eb033a1594213813a82cb282c4d1807d1159058629085070152058444f82c9112d01860c58061026612fc0ba816500a605ea0baca0d134a22bc017807c82cf227c06b888882cb28344c989e5080a00d45ac415f93f200d40af40bf894602fa09ec007027a153a0b0c991113a05844fb413d800e0fcc0b28521027a206c4c9889f13ca0cc41458404827b187c2ff816701c2264440a8897027a26720b3c0530bde16320b2c165097e28320b2c5ff097e057e4fc865d1349057647d888901530ddc05441338b5206144c940bf89722812003ca11000e251c4fd89e706aa12fc50f403f821a043c08e8146800f001c036886500b627ec01f80bf01de0fcc4508995041e0a940a380cb021904161e9810c807f01b4432805b13f602fc4f38035007d001e003806d0335001e4fd800700ca2652003c81d0052279c10584bf143e0a9c2c68291000d02fe0708994806f198401b80ba8117251c4fd89e707aa098c1aa808b143e12fc5084037806e041403480bf128e068405a8a1e820b00dc09981050c3104ce4a3805f80be2652082c06d07f6016c05fc0bf02e100de05d803706e201a40e282e902be106c303860b0c1e2c7c04c81970b0a059c08282a5040204cc080c51302d502de1b889fb13ce082c05b899480c3018402d884c807b00bc1bb80c0806f020c224803d038a040401b802f07e6154201bc06d023200dc00e83f310b62134152837707be174418a8286823301940bc410180da07144fd899510ca0a94080800104920fcc450810b86ee083c087865302190406152806513ce00d42c84037806e04640ca849d0ba6040458f8571097e082c59d8175038e08742c682bd05ae096411082a703b61ee40b2403f897e082c2c78a1e807b00f450c8a3f032600fc41380291342024e0498038807f00f451a803d104e064c51f8a071342286401480e507e2129c52a861d00ca04b415284bf14b210740bb403d807a00fc17480690216208440d81871031042e00b837100520cf40aa80e11401019e1b8806906060c442d6403f807a0dc4509881d00520ba40af81550c0e2cac58f831f007e071c4f3405f93f614a44f3403d807a2844517881f05d204e4014801709be175c4f5806713fd00f61f981890c3e00f40858821114a0b044cd833106ee083c1af848500be18040ae85f6821700f40c481c50386206c4028815054a0ddc03e83df062a042a0e2c0e301ca264a0e1c0170c3e070a01ec189103a22844ca89fb041e0ddc03e82a507be17445958b4d0079070e08c85d30386264c4f284bf080a28320e1c1190ba615c425f820b07c22694290858c830712e410c40d98306280406c88ec8373086c509417b913a22bc426820b054e05ea0cfc415033b0fac1db410580d20dc43d689e5006a082c2d58175038e101459d870b09c60a7c1518281044204140f241998832181201ec31f007a0a720c7c02f0066223a0c5c02f006a22720c4c02f005220120c3c2a5083616aa05bc2a5083602da008c05b030e00445ac418581c206120c3c05b03f1061606b88de8307035c07288f482f7016c2c6417980b6216a0bbc17b025505d61058b1682c30ddc23d415786ee0ffa02fc37700be0c0a0a1c2e3144504f61bb8211066504560fa827a8227085407f40fb848e0c1204ec043013903c601680f1033d033e25b8a16804b009417440cb84ae09ca04bc2a908fd009604b8025142200942a7409789560094316406787c228d2012c449014a009400a80cb09ae050c1e9806701862ccc076814307a607fc30e81d90c2e182420d83490ae212ac42c82bf0a4a21c2033c0970542019c11282d11429019e10981ff0c3a076430b82690836) (ReplayFast.packedGroup 6 0x10c5338043137e112407980e701d6030c15280650086039c07580d1141e037405b823f094a146c29f806f028a2afc06980af10fe07c405140fb806a03ea058c0b1045503e64f3805d10e9020e0d480828197136430d8216817f038c05f40b98196060409b856504ae02e2065c1290196121a07bc4bd004903c627a815881bf007c2de40dd941e089456240c9847a299a045c3d714d500be0328274805700bc015895c80f30324035841f055601e2042cb3305c101e6042816d02d201e40cb81f10c16022a063c069018d018620f806081b701a42dd40d981d62cca06bc41b02d5035601a858681a700d42b640c780b6221a005c00b0c3a0aa4095841d077205ca05fc0bf025902f6009836107d6102c18440b181ba0d2a055c031014902a60708358814b098c3f9403d806a00f2050c06d0049024e01a803102a10016308800480f702a4050405180a2097203bc0010149018e00d81c0807b0a2404940098cbe001e03b80bb0ade035c0a1800701aa12fc012814d042200240588375096e01ec06d4009897e002450884a3096e28ca004c03d05d1001e06a80070156018c00440ab81b228d2031c007009e018c05880bd018e09ac06980ab0ce1031e4fd80c7003a218a06cc0d9140d02f60bf819b04d6146410f40b19422009413c406380c6013c040c53f0891018e03b80e50ae606e2003c0d50686009400381c500c5001e0bf8007054e02c2031c063005a002c307808108320eb429f8a06810329640408a0c8163001c0cc819281030dd41048063005a0f9421980b101e2020431980bd09c5036e50b80171049036607284bd14322964021853f003a01b432b40d780ee02ec2b780d701b212ec00040d988920dcc02782090881035e04180cd897a000203bc01501aa00044f48a0f0002005405280cd145a12fc51089fd00ee1952066c0150746035c51584a714520e944fe83eb04d6033206bc0150bfa27f206ac4b50505034e224804f0af617f42b740cf802a283a066c94d002a2522063c015140208c403640bf832e1e9405f40c596ae0bec2f48496818707ec0218910817f2cfc07282a9083a046c080823a81730f4c22e4077944e029403b804a800b001450a40b78046007c48840af9192010c45d405d80360172054c02300362212053c001144d02960048a2681470d940a0409b870e2882037c2a500dd02660048a3e812f002450c408b89ce1832044c06501c22d64223405d80b62d6402e407d81be0cea037c05b0229019e23b814280c303540fa816e80bf127c0a7405d80b6031202cc23f00b900461558010809b127c255805b1105010602189e6807b0dd401681548013135c0044037804e044a009c0eb03390026009803d006e009425f8008807f106c02c4037806e280440d82c71326279401384390c6100de004803d014a00dc174850f0b0a0f8425b8134806f12fc04140138002004a004c0010012004e00a81428013112401e828d009e004c004802501b202ec01b80c300da0dac1dd8097007e213201bc8ef007e2282009c03d001200941c0806f051a073c03e89e705620102004c04f0012280440d82c71326148401b89e4801300f4052804f03060ba415481a701b200040098009103e00dc4f5403f883a15e410785d70baa167430d87a5075203e402e403d8002050a01bc20b004e18aa009c3b5002604bc21a881c802723ac1dd89e68013288447980250026207a003c1e9143d001600e8868800703ac1f940018002000c00280070cc203a41d180d1001213cc4c982bb00ca12fc4ff83710c06280a004c0eb01d20e8c01b82e90a5212fc00485290066034403389ea806f13ac176813d1285001e00080050746286402f84e8800b00040028001000e010c05d4007800612fc50880b71425000e00080030cc2001c07580e901a200dc4a28a0d13260aec01983f10c1e159c05f89fe806f03a401b802106d500de075815f02e20d542b8400781d601f2001c0010006001650c8043147d000e00080031426287c00089fb054e001404589e701ce082c4ca88ef165e10742eb859d0c3603dc0954003808613f2000c661006e000c000803f0cbe013400384c500ee0edc1e98319049d001e01b80030002001c0c7803f0cbe01340348371007a0aca026c9fb00ee0edc1e981fd0c020bc4067403f8002001c0c780030cbe083c01f89450112283201fc37100d200fc107804d054e133c08483110ba22cac1e2404d8152256201fc20f128e27ec50f8061054e00fa003c0370006000408b8007009a154417484c500ee0a9408283b6809b14ac0348371074627ec450802f041e01dc1db83d3021a1c2c14a8b1d018e0b6c152843d0c0201342344077882a1814014c2a505d1001e0018001006e062c1b880af0052067420a85430c0e2cac18f831506e2062c014819d082a150c3038b2b063e0cb4307858501322c7c5a6849d07d601dc08b806900ce128c00380a7041e026c1ca80a302ae15e42ab8555031a0a640c840a7831601a40b383970801001e4fc81a3000d00a603b818b00d2029c01483970802042c2908544814f01dc0c5811700d20dc4033813301720e5c200810b054e160a03bc11706e201dc0ce84150a86181c5958411100a20ac117881a80ef01dc0bf81250536005c41585fd105101de0c5806906e2019c05c8077072e1004107834505d1))) (q (q (ReplayFast.packedGroup 6 0x25440058a528023003c1748449004e03940048a1f142e0044009400f896a000622480290002019c0048343004a0124174841b001e0d0c0008067004a01a422480e5006e209a007c41b00d211240728b1b0196175a001c219000600540078490800b01140044003800a112425a839f093e000c19a84b700322b8c46b8023035d006619a80030c960954040401380b22192007c4ab002a078c002c4b50001000e0018001066a003c02b80fb00bd000e002801900260004112801d0046007c00d8049000602f4036401d827a0ab2009c01d0ab60a940028013082a003c001806b00e2127443b84cb0001007600c8005002610541f5833514da269c03282a5003a21d4001807106e20234250882f0c16065c0b580fd0302159447f401d81b2001200cc08f000100160798019000a00c400e802b0041007600e802c806300544cb802b058a283a002c019000a03cc0668031006612ac3104033819a12fc13183350066072401184610ad6231a019c1c9095618940da80aa8063001400c80f300b200c408c804d006300c406684ef039100c625f8031066a01ec019803b00b600fc42f403b80b621ca019c4bf00f60724027401981e60cd40308033003215bc25589a7054a03e200cc063000b0064030801901e6098c018800500760074255801501ba0cd4264807c803b08941318015058a016419a80150a1a007201dc0150032078c067400581e600c41318019066a0054063802d16ae01042f4803b000a0d3c25380ce800b0054025822514520014053404b802a2be40028af6805b0054162845b019d006600c80f30586001400082250956127c047805315c5006607a807100d203cc0198335000a00b4019807100d2012c53883970032016412d82d9134d012e0118000805b01540a54021802a16ba002c2e9000a112400a802100ca002407082a507260312010c0210126096a00eca67005a22ea002c051096a12ac17f8051095612d400a835305d201442558139096a017403c801d074a012c1e9841500de0164002886710b2165c078406f80b2199202ec4b5094600ac4a8405185d202c4028813913f6279c508894704c60a9425a8a170976287c11d841f0bd217941a8807280a302c4174801500ba01444ad8a6714be056c0fb84b514dd017600a844901aa0a9402e806e807f1124044806504c600fa037c49f00dd01f600a809a80a30164028405586e203fc06083d3082a0152005c00b017d01e6005808480ef002c050404980160122037c00b056901b600582b880c7002c036405980162cca02ac00b076d003e005800e808b002c1f9404381c6035a020c40d089100b61428448805711142244021805a00aa006c0630891002e1e08041001600340108043008a075402a8a15141e0b4407b8a1f06aa286202ac021008601140ea800d03a62af4023c64f00490116020800b0062008402180d1008a089424f8ae3138a0aa40524045801600c401080410086034450a82d1143e0254052400d80420e8c00581170782136c020800b04c6008402180d1008e2c5c59e800d0bd208dc11d81b3054a2652006c1cd040a002c01083d50082098c018804301a200345b081a504e20c8c03e8123065a0dbc0c0809f027e011405980551011011e005802107aa01041318031008603442e585c916c2069430d87a504e20c8c08f807d074e0eac11b84d307f20e34231843b09f21e6c0814041808213dc01040418042010c21b4021889201040748015008e016401083da80b3011c0058059008203a400a899705be1112023c00b00b200c402080e901a2008403788df00ca01dc2f4804716ad01de0208059004203a4037801500ee002c13180d1007612ec47e404780b20084037800b04c6178c2f28b1f0ba62cf40e68009008203a400a80770016045c00681a7008e12f404888f280df0164005826305d201bc03c82350bc6179458f85d3167a06b4223407984c606dc0d8844716420bca037c0650016098c01880d102b600fe03781ab06d1008601f802080df01940564021808203a400a8077004212d4098402180b2002c50a899d0042111202cc0590add018600a80c880b30104074803f05aa23fa01fc4ab007d00be1c9802e8083022c05d817d0082002c13180d1044a12ac230844500ca06ec0a94041813a2a6201fc649073e007c24f89c5088a002e07980eb001600fc26e84e8807f00fc00580f301ce03ac25584b5013100fe00580f301d600fc32684e8807f002c25584a3098d002e00580f3007e112402c813901ce00940d3804305d203440208a1104de2072020c04305d2039c0758225087e010202cc0f30086039c25e809700b2129425c837e80b303cc0738043097a025c24f8add01e6039c021803f097a025c25f8461094a0f842ea87a5086208fc25c8918808300941ce8225008603440208539022617a4013880d00b22102020c39d044a244c41d8acf047e0aa401380a8807f010c150400b80c2002c1cf80610082002e02180f30222112402180e7001623bc11285df09de247a005c449054a019401a804301ce037c000800b097a2842005c44900ca00d415280df0002002402180d1007e219425d8a1f077a01e450d81a70015018602180f301ce03ac0688449137e0194152806f0146030c50780dd157202dc06f80610a7e034c43f8079015d028e0218a6680df) (ReplayFast.packedGroup 3 0x127c0068005000e00d403384ab004a20f2003c44900020f0400d80e5018a08cc0d98362800b000422483c1016a0394034800d093e07d41a180db000a00d403380251095001622483c10002006c0fa80e5037d00062b7800301760004002808280030d0c000800705d200f4033802506cd001e0008343000e1ec440e802500ce00d4004800f05d1002617480090002207402c80ef06860094033886500d21124152841b079a021c4a38a17017212dc50f4001800212ec005400f88920a9403480e5025a00ac1c78155007210ac1c281970716110c1fa8465040e01d4021400b85d2009c0348449001e004407684a3002e)) (q (ReplayFast.packedGroup 2 0x9c03f4005878200040028343000e00d40138067093e0094401400788920004003806901ca002415380db03760312004c001016a12ac0028884800f000422480b5000a01a400384ab00120a9c44240098892000407281bd0189001e1e08001068600d40138067004a01fa002c44900020f04034834301ca) (q (ReplayFast.packedGroup 1 0x2b4400280070782000401a8067008e0f04000849f094a009c42284b910910016002800788920004072802f05d100161e08005006a019c03b83c10002) (ReplayFast.packedGroup 0 0x4001849f0956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17914 : (runProg 6 (evenMask 217) (s17914,get4 s17914 0) p17914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h77 h82 h83 h85 h89 h98 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have good : Claims4 f s17914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6721 u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u85 85),(R (R Z7515 u82 82) u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2269 112),Z3645⟩,⟨⟨Z277,(R Z6993 u98 98),Z277,Z277⟩,⟨(R u32 Z1418 32),(R Z7609 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2463 48),Z4929⟩,⟨⟨Z489,(R Z7219 u83 83),Z489,Z489⟩,⟨(R u96 Z1649 96),(R Z7806 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2995 u121 121),Z5533⟩,⟨⟨Z724,Z7373,Z724,Z724⟩,Z2016,Z3326,Z6168⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6799 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1212 32),(R Z7531 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2318,Z3710⟩,⟨⟨Z321,(R (R Z7085 u82 82) u98 98),Z321,Z321⟩,⟨(R u21 Z1477 21),(R (R Z7695 u89 89) u98 98),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u50 (R u49 Z2527 49) 50),Z5063⟩,⟨⟨Z534,Z7258,Z534,Z534⟩,(R (R Z1789 u33 33) u51 51),Z3078,Z5731⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7407 u77 77) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2074 112),Z3430,(R Z6324 u77 77)⟩⟩,⟨⟨⟨Z158,(R Z6847 u98 98),Z158,Z158⟩,⟨Z1316,(R Z7550 u82 82),Z1316,Z1316⟩,(R u48 Z2352 48),Z3859⟩,⟨⟨Z375,(R (R Z7131 u98 98) u116 116),Z375,Z375⟩,⟨(R u32 Z1531 32),(R Z7738 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u117 (R Z2731 u85 85) 117),Z5196⟩,⟨⟨Z567,(R Z7303 u77 77),Z567,Z567⟩,(R (R Z1870 u98 98) u116 116),(R Z3154 u121 121),Z5810⟩,⟨⟨Z941,(R (R Z7445 u77 77) u98 98),Z941,Z941⟩,Z2159,Z3467,(R (R Z6512 u89 89) u116 116)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6946 u82 82) u83 83),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1372,(R (R Z7580 u83 83) u89 89),Z1372,Z1372⟩,(R u48 Z2402 48),Z3886⟩,⟨⟨(R u1 Z423 1),(R (R Z7189 u77 77) u83 83),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1579 32),(R (R Z7757 u98 98) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2810 u51 51) u53 53),Z5268⟩,⟨⟨Z634,(R (R Z7326 u83 83) u116 116),Z634,Z634⟩,Z1943,Z3261,Z5934⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z7482 u77 77),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,Z2223,Z3533,Z6612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6738 u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u21 Z1160 21),(R (R Z7519 u82 82) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2279 112),Z3665⟩,⟨⟨Z289,(R Z7039 u82 82),Z289,Z289⟩,⟨(R u32 Z1432 32),(R (R Z7618 u83 83) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2474 112),Z4933⟩,⟨⟨Z497,(R (R Z7242 u89 89) u116 116),Z497,Z497⟩,⟨(R u96 Z1654 96),(R Z7818 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3005,Z5580⟩,⟨⟨Z745,(R Z7384 u116 116),Z745,Z745⟩,Z2027,Z3333,(R Z6244 u83 83)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6804 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1221 32),(R Z7536 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2333,Z3759⟩,⟨⟨Z340,(R Z7091 u82 82),Z340,Z340⟩,⟨Z1485,(R Z7707 u89 89),Z1485,Z1485⟩,(R u50 (R u49 Z2531 49) 50),Z5116⟩,⟨⟨Z541,(R Z7272 u116 116),Z541,Z541⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z3104 u116 116),Z5746⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7415 u77 77) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2108 u33 33) u57 57),Z3443,(R Z6344 u77 77)⟩⟩,⟨⟨⟨Z185,(R Z6869 u116 116),Z185,Z185⟩,⟨Z1333,(R (R Z7554 u82 82) u116 116),Z1333,Z1333⟩,(R u48 Z2363 48),Z3864⟩,⟨⟨Z380,Z7138,Z380,Z380⟩,⟨(R u32 Z1535 32),(R (R Z7742 u98 98) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2748,Z5201⟩,⟨⟨Z593,(R Z7311 u82 82),Z593,Z593⟩,(R (R Z1896 u33 33) u53 53),Z3182,Z5834⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z7449 u77 77) u98 98),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2169,Z3503,(R Z6532 u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z6953 u82 82) u116 116),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1377,(R (R Z7589 u83 83) u98 98),Z1377,Z1377⟩,(R u48 Z2408 48),Z4875⟩,⟨⟨(R u65 Z441 65),(R Z7201 u77 77),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1604 96),(R Z7764 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2866,Z5275⟩,⟨⟨Z643,(R Z7353 u98 98),Z643,Z643⟩,(R Z1972 u98 98),(R u48 (R u32 Z3283 32) 48),Z5996⟩,⟨⟨(R u21 Z1056 21),(R (R Z7492 u82 82) u83 83),(R u21 Z1056 21),(R u21 Z1056 21)⟩,Z2230,Z3560,Z6652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6765 u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R (R Z7523 u82 82) u98 98),Z1167,Z1167⟩,(R u112 Z2286 112),Z3677⟩,⟨⟨(R Z296 u66 66),(R Z7058 u98 98),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1446 96),(R Z7623 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2479 112),Z4969⟩,⟨⟨(R Z506 u66 66),(R Z7248 u98 98),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u50 Z1724 50),(R Z7835 u116 116),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3044,Z5603⟩,⟨⟨(R Z771 u77 77),(R (R (R Z7398 u77 77) u82 82) u83 83),(R Z771 u77 77),(R Z771 u77 77)⟩,(R u48 Z2039 48),Z3384,Z6276⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6829 u89 89) u98 98),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1245 96),(R (R Z7540 u82 82) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2344 u77 77),Z3823⟩,⟨⟨(R Z349 u67 67),(R (R Z7097 u83 83) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7718 u89 89) u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2646,Z5164⟩,⟨⟨Z548,Z7283,Z548,Z548⟩,Z1822,Z3115,Z5751⟩,⟨⟨Z897,(R (R Z7422 u77 77) u83 83),Z897,Z897⟩,(R (R Z2130 u97 97) u121 121),Z3449,(R (R Z6363 u82 82) u98 98)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6903 u82 82),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z7559 u82 82),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u112 Z2377 112),Z3873⟩,⟨⟨Z406,Z7153,Z406,Z406⟩,⟨(R u96 Z1557 96),(R (R Z7748 u98 98) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 Z2753 50),Z5236⟩,⟨⟨Z614,(R Z7315 u82 82),Z614,Z614⟩,Z1906,Z3211,Z5862⟩,⟨⟨Z992,(R Z7461 u77 77),Z992,Z992⟩,(R Z2188 u98 98),Z3519,(R (R Z6548 u98 98) u116 116)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R Z6957 u82 82),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7593 u83 83) u98 98),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2431 112),Z4921⟩,⟨⟨Z471,(R Z7206 u82 82),Z471,Z471⟩,⟨(R u32 Z1628 32),(R Z7770 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2958,Z5389⟩,⟨⟨Z677,(R Z7358 u98 98),Z677,Z677⟩,Z1989,(R u112 (R u96 Z3309 96) 112),Z6040⟩,⟨⟨Z1095,(R (R Z7496 u82 82) u83 83),Z1095,Z1095⟩,Z2238,Z3579,(R Z6672 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6793 u82 82) u83 83),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u85 85),(R (R Z7527 u82 82) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2312,Z3703⟩,⟨⟨Z308,(R (R Z7072 u77 77) u98 98),Z308,Z308⟩,⟨(R u96 Z1456 96),(R (R Z7690 u89 89) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u50 (R u49 Z2523 49) 50),Z5053⟩,⟨⟨Z518,(R Z7252 u98 98),Z518,Z518⟩,(R u50 Z1731 50),(R (R Z3049 u115 115) u121 121),Z5659⟩,⟨⟨Z775,(R (R Z7403 u77 77) u82 82),Z775,Z775⟩,(R u112 Z2058 112),Z3394,(R (R Z6308 u77 77) u89 89)⟩⟩,⟨⟨⟨Z152,(R Z6839 u98 98),Z152,Z152⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7545 u82 82),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,Z2348,Z3827⟩,⟨⟨Z357,(R (R Z7118 u89 89) u98 98),Z357,Z357⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z7733 u98 98),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u117 (R u113 Z2713 113) 117),Z5192⟩,⟨⟨(R Z560 u67 67),(R (R Z7297 u77 77) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1853,Z3141,Z5785⟩,⟨⟨(R u50 Z901 50),(R (R Z7440 u77 77) u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2136,Z3455,(R Z6397 u82 82)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6918 u82 82),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1362,(R Z7563 u82 82),Z1362,Z1362⟩,(R u112 Z2388 112),Z3877⟩,⟨⟨(R u1 Z415 1),(R Z7174 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1575 32),(R Z7753 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2795,Z5253⟩,⟨⟨Z622,(R Z7319 u82 82),Z622,Z622⟩,Z1924,Z3234,Z5867⟩,⟨⟨Z1008,(R Z7473 u77 77),Z1008,Z1008⟩,Z2208,Z3525,(R Z6580 u116 116)⟩⟩,⟨⟨⟨Z263,(R (R Z6986 u89 89) u116 116),Z263,Z263⟩,⟨(R Z1411 u83 83),(R (R Z7599 u83 83) u116 116),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u112 Z2435 112),Z4925⟩,⟨⟨Z478,(R Z7211 u82 82),Z478,Z478⟩,⟨(R u96 Z1644 96),Z7795,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 Z2966 50),Z5505⟩,⟨⟨Z697,Z7362,Z697,Z697⟩,Z1999,Z3321,Z6092⟩,⟨⟨(R u21 Z1105 21),(R (R Z7500 u82 82) u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2253 48),Z3615,Z6704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6725 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1147 u82 82),(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u112 Z2273 112),Z3649⟩,⟨⟨Z281,(R (R Z6995 u98 98) u116 116),Z281,Z281⟩,⟨(R u32 Z1420 32),(R Z7610 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2471 48),Z4930⟩,⟨⟨Z491,(R (R Z7221 u83 83) u116 116),Z491,Z491⟩,⟨(R u96 Z1651 96),(R Z7807 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2997 u114 114) u121 121),Z5537⟩,⟨⟨Z735,Z7375,Z735,Z735⟩,Z2020,Z3327,(R Z6212 u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6800 u82 82) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),(R (R Z7533 u82 82) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2326,Z3741⟩,⟨⟨Z323,(R Z7087 u82 82),Z323,Z323⟩,⟨(R u21 Z1480 21),(R (R Z7696 u89 89) u98 98),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u50 (R u49 Z2528 49) 50),Z5087⟩,⟨⟨Z536,(R Z7259 u116 116),Z536,Z536⟩,(R (R Z1791 u33 33) u51 51),Z3082,Z5742⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7409 u77 77) u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2083,Z3433,(R (R Z6328 u77 77) u116 116)⟩⟩,⟨⟨⟨Z159,Z6856,Z159,Z159⟩,⟨Z1317,(R Z7551 u82 82),Z1317,Z1317⟩,(R u48 Z2359 48),Z3860⟩,⟨⟨Z377,(R Z7133 u98 98),Z377,Z377⟩,⟨(R u32 Z1532 32),(R Z7739 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2734,Z5197⟩,⟨⟨Z588,(R (R Z7307 u82 82) u83 83),Z588,Z588⟩,Z1871,Z3158,Z5813⟩,⟨⟨Z953,(R (R Z7446 u77 77) u98 98),Z953,Z953⟩,Z2162,Z3495,(R Z6516 u89 89)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6948 u82 82) u89 89),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,(R (R (R Z7582 u83 83) u89 89) u116 116),Z1374,Z1374⟩,(R u48 Z2405 48),Z4767⟩,⟨⟨(R u1 Z424 1),(R (R Z7192 u77 77) u98 98),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1581 32),(R (R Z7758 u98 98) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2813 u51 51) u53 53),Z5270⟩,⟨⟨Z637,(R (R Z7343 u89 89) u98 98),Z637,Z637⟩,Z1950,Z3264,Z5942⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z7488 u77 77),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2226,Z3555,Z6628⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6750 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u21 Z1161 21),(R (R Z7520 u82 82) u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2280 112),Z3666⟩,⟨⟨Z293,(R Z7043 u98 98),Z293,Z293⟩,⟨(R u96 Z1440 96),(R (R Z7619 u83 83) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2475 112),Z4934⟩,⟨⟨Z498,(R Z7243 u89 89),Z498,Z498⟩,⟨(R u96 Z1656 96),(R Z7822 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3009,Z5582⟩,⟨⟨Z746,(R Z7386 u116 116),Z746,Z746⟩,(R u48 Z2032 48),Z3337,(R Z6256 u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6805 u82 82),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1232 96),(R Z7537 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2338,Z3763⟩,⟨⟨Z341,(R Z7092 u82 82),Z341,Z341⟩,⟨(R u21 Z1486 21),(R Z7708 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u50 (R u49 Z2532 49) 50),Z5122⟩,⟨⟨Z542,(R Z7278 u116 116),Z542,Z542⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3105,Z5748⟩,⟨⟨Z894,(R (R Z7416 u77 77) u83 83),Z894,Z894⟩,(R (R Z2109 u33 33) u57 57),Z3445,(R Z6348 u77 77)⟩⟩,⟨⟨⟨Z186,(R Z6873 u116 116),Z186,Z186⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7555 u82 82) u116 116),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2364 48),Z3868⟩,⟨⟨Z392,Z7145,Z392,Z392⟩,⟨(R u96 Z1547 96),(R Z7744 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2749,Z5205⟩,⟨⟨Z599,(R Z7312 u82 82),Z599,Z599⟩,(R (R Z1897 u33 33) u53 53),Z3184,Z5849⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z7451 u77 77) u98 98),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2172,Z3505,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6954 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1379,(R (R Z7590 u83 83) u98 98),Z1379,Z1379⟩,(R u48 Z2409 48),Z4900⟩,⟨⟨(R u65 Z447 65),(R (R Z7202 u82 82) u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1605 96),(R Z7765 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2891 u116 116),Z5309⟩,⟨⟨Z644,(R Z7354 u98 98),Z644,Z644⟩,Z1974,(R u48 (R u32 Z3284 32) 48),(R Z6008 u116 116)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z7493 u82 82) u83 83),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2231,Z3561,(R Z6656 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6768 u89 89),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R Z7524 u82 82) u98 98),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u112 Z2287 112),Z3680⟩,⟨⟨(R Z298 u66 66),Z7059,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1450 96),(R Z7626 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2482 112),Z5011⟩,⟨⟨(R Z507 u66 66),(R Z7249 u98 98),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u50 Z1726 50),(R Z7840 u116 116),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z3046 u115 115) u121 121),Z5624⟩,⟨⟨(R Z772 u77 77),(R (R (R Z7400 u77 77) u82 82) u89 89),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u48 Z2045 48),Z3385,Z6280⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6831 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1255,(R Z7541 u82 82),Z1255,Z1255⟩,(R Z2345 u77 77),Z3824⟩,⟨⟨(R Z352 u67 67),(R Z7099 u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7719 u89 89) u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,Z2648,Z5186⟩,⟨⟨Z550,Z7286,Z550,Z550⟩,Z1828,Z3121,Z5752⟩,⟨⟨(R u50 Z898 50),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u50 Z898 50),(R u50 Z898 50)⟩,(R (R Z2133 u97 97) u121 121),Z3451,(R (R Z6364 u82 82) u98 98)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6906 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z7560 u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u112 Z2378 112),Z3874⟩,⟨⟨(R u1 Z408 1),(R Z7158 u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1561 96),(R Z7749 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2754,Z5237⟩,⟨⟨Z616,(R Z7316 u82 82),Z616,Z616⟩,(R u117 Z1907 117),Z3222,Z5864⟩,⟨⟨Z993,(R (R Z7462 u77 77) u116 116),Z993,Z993⟩,Z2189,Z3521,(R Z6552 u98 98)⟩⟩,⟨⟨⟨Z247,(R Z6958 u82 82),Z247,Z247⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7594 u83 83) u98 98),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2432 112),Z4922⟩,⟨⟨Z472,(R Z7207 u82 82),Z472,Z472⟩,⟨(R u32 Z1629 32),Z7774,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2959,Z5414⟩,⟨⟨Z678,(R Z7359 u98 98),Z678,Z678⟩,Z1990,(R u112 (R u96 Z3310 96) 112),(R Z6044 u77 77)⟩,⟨⟨(R u21 Z1100 21),(R (R Z7497 u82 82) u83 83),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2242,Z3591,Z6676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6795 u82 82) u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1200 u83 83) u85 85),(R (R Z7528 u82 82) u98 98),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2313,Z3704⟩,⟨⟨Z309,(R Z7077 u77 77),Z309,Z309⟩,⟨(R u96 Z1457 96),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u50 (R u49 Z2524 49) 50),Z5056⟩,⟨⟨Z519,(R Z7253 u98 98),Z519,Z519⟩,(R u50 Z1732 50),(R (R Z3051 u115 115) u121 121),Z5704⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7404 u77 77) u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2061 112),Z3424,(R (R Z6311 u77 77) u98 98)⟩⟩,⟨⟨⟨Z153,(R Z6840 u98 98),Z153,Z153⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z7546 u82 82) u116 116),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u48 Z2349 48),Z3829⟩,⟨⟨Z359,(R Z7128 u98 98),Z359,Z359⟩,⟨(R u32 Z1520 32),(R Z7734 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u117 (R u113 Z2718 113) 117),Z5193⟩,⟨⟨(R Z562 u67 67),(R Z7299 u77 77),(R Z562 u67 67),(R Z562 u67 67)⟩,(R (R Z1865 u98 98) u116 116),(R u117 Z3145 117),Z5787⟩,⟨⟨(R u50 Z902 50),(R (R Z7441 u77 77) u89 89),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2145,Z3456,(R Z6432 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R Z6932 u77 77) u82 82),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1363,(R Z7565 u82 82),Z1363,Z1363⟩,(R u112 Z2389 112),Z3878⟩,⟨⟨(R u1 Z417 1),(R Z7178 u98 98),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1576 32),(R (R Z7754 u98 98) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2796,Z5258⟩,⟨⟨Z628,(R (R Z7322 u83 83) u98 98),Z628,Z628⟩,Z1930,Z3236,Z5870⟩,⟨⟨Z1015,(R (R Z7474 u77 77) u116 116),Z1015,Z1015⟩,Z2209,Z3528,Z6584⟩⟩,⟨⟨⟨Z267,(R Z6989 u89 89),Z267,Z267⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7606 u83 83) u116 116),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u112 Z2436 112),Z4926⟩,⟨⟨Z479,(R Z7213 u82 82),Z479,Z479⟩,⟨(R u96 Z1645 96),(R Z7797 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2984,Z5508⟩,⟨⟨Z715,(R Z7364 u116 116),Z715,Z715⟩,Z2009,Z3323,Z6108⟩,⟨⟨Z1121,(R (R (R Z7512 u82 82) u89 89) u98 98),Z1121,Z1121⟩,(R u48 Z2254 48),Z3616,Z6708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6734 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R (R Z7517 u82 82) u89 89),Z1148,Z1148⟩,(R u112 Z2274 112),Z3651⟩,⟨⟨Z282,(R Z7000 u98 98),Z282,Z282⟩,⟨(R u32 Z1426 32),(R Z7611 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2472 112),Z4931⟩,⟨⟨Z492,(R Z7224 u83 83),Z492,Z492⟩,⟨(R u96 Z1652 96),Z7808,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2998 u114 114),Z5541⟩,⟨⟨Z741,(R Z7377 u116 116),Z741,Z741⟩,Z2021,Z3328,Z6224⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6801 u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1216 32),(R Z7534 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2327,Z3756⟩,⟨⟨Z326,(R Z7088 u82 82),Z326,Z326⟩,⟨(R u21 Z1483 21),(R (R Z7699 u89 89) u116 116),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u50 (R u49 Z2529 49) 50),Z5101⟩,⟨⟨Z538,(R Z7266 u116 116),Z538,Z538⟩,(R (R Z1813 u67 67) u97 97),Z3101,Z5743⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7410 u77 77) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2084,Z3434,(R Z6332 u77 77)⟩⟩,⟨⟨⟨Z161,(R Z6857 u116 116),Z161,Z161⟩,⟨Z1327,(R (R Z7552 u82 82) u116 116),Z1327,Z1327⟩,(R u48 Z2360 48),Z3861⟩,⟨⟨Z378,(R Z7134 u98 98),Z378,Z378⟩,⟨(R u32 Z1533 32),(R Z7740 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u50 Z2746 50),Z5198⟩,⟨⟨Z590,(R (R Z7309 u82 82) u89 89),Z590,Z590⟩,(R (R Z1892 u33 33) u53 53),Z3180,Z5815⟩,⟨⟨(R Z957 u17 17),(R (R (R Z7447 u77 77) u98 98) u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2166,Z3500,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6949 u82 82) u98 98),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1375,(R (R Z7583 u83 83) u89 89),Z1375,Z1375⟩,(R u48 Z2406 48),Z4812⟩,⟨⟨(R u1 Z426 1),(R Z7194 u77 77),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1599 96),(R Z7761 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2838 u115 115),Z5271⟩,⟨⟨Z639,(R (R Z7347 u89 89) u116 116),Z639,Z639⟩,Z1960,(R u48 (R u32 Z3274 32) 48),Z5956⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2228,Z3557,(R Z6632 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6754 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1162 21),(R (R Z7521 u82 82) u89 89),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 Z2281 112),Z3668⟩,⟨⟨(R Z294 u66 66),Z7048,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z7620 u83 83) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2477 112),Z4935⟩,⟨⟨Z501,(R Z7246 u89 89),Z501,Z501⟩,⟨(R u96 Z1657 96),Z7826,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3018,Z5583⟩,⟨⟨Z747,(R Z7387 u116 116),Z747,Z747⟩,(R u48 Z2035 48),Z3339,Z6260⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6807 u83 83) u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),(R Z7538 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2342,Z3820⟩,⟨⟨(R Z347 u67 67),(R Z7093 u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1489,(R Z7710 u89 89),Z1489,Z1489⟩,(R u50 Z2639 50),Z5126⟩,⟨⟨Z544,(R Z7279 u116 116),Z544,Z544⟩,Z1818,Z3108,Z5749⟩,⟨⟨Z895,(R (R (R Z7417 u77 77) u83 83) u116 116),Z895,Z895⟩,Z2110,Z3446,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨Z187,(R Z6887 u82 82),Z187,Z187⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7556 u82 82) u116 116),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u112 Z2375 112),Z3869⟩,⟨⟨Z403,(R Z7146 u116 116),Z403,Z403⟩,⟨(R u96 Z1548 96),(R Z7746 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2750,Z5212⟩,⟨⟨Z612,(R Z7313 u82 82),Z612,Z612⟩,Z1899,Z3201,Z5852⟩,⟨⟨Z989,(R (R Z7452 u77 77) u98 98),Z989,Z989⟩,(R Z2183 u98 98),Z3506,(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6955 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R (R (R Z7591 u83 83) u98 98) u116 116),Z1380,Z1380⟩,(R u48 Z2411 48),Z4903⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z7204 u82 82) u89 89),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1606 96),(R Z7766 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2892 u116 116),Z5312⟩,⟨⟨Z671,(R Z7355 u98 98),Z671,Z671⟩,(R Z1976 u98 98),(R u112 (R u96 Z3300 96) 112),Z6012⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7494 u82 82) u83 83),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2232,Z3564,(R Z6664 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6779 u77 77) u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R (R Z7525 u82 82) u98 98) u116 116),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2295,Z3699⟩,⟨⟨(R Z299 u66 66),(R Z7062 u116 116),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1451 96),(R (R Z7688 u89 89) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2484 112),Z5013⟩,⟨⟨(R Z509 u66 66),(R Z7250 u98 98),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u50 Z1728 50),(R (R Z3047 u115 115) u121 121),Z5649⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7401 u77 77) u82 82) u98 98),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u48 Z2048 48),Z3388,Z6284⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6833 u89 89) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1275 u17 17),(R Z7542 u82 82),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R Z2346 u77 77),Z3825⟩,⟨⟨Z353,(R (R Z7101 u83 83) u116 116),Z353,Z353⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7723 u89 89),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u117 (R u113 Z2708 113) 117),Z5189⟩,⟨⟨Z551,(R (R Z7293 u77 77) u82 82),Z551,Z551⟩,Z1834,(R (R Z3130 u53 53) u57 57),Z5760⟩,⟨⟨(R u50 Z899 50),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u50 Z899 50),(R u50 Z899 50)⟩,(R (R Z2134 u97 97) u121 121),Z3452,(R (R Z6378 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6907 u98 98),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1359 u82 82),(R Z7561 u82 82),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 Z2385 112),Z3875⟩,⟨⟨(R u1 Z411 1),(R Z7159 u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1572,(R Z7750 u98 98),Z1572,Z1572⟩,(R Z2786 u114 114),Z5242⟩,⟨⟨Z617,(R Z7317 u82 82),Z617,Z617⟩,(R u117 Z1911 117),Z3225,Z5865⟩,⟨⟨Z999,(R Z7469 u77 77),Z999,Z999⟩,Z2204,Z3522,(R Z6556 u98 98)⟩⟩,⟨⟨⟨Z261,(R (R Z6961 u83 83) u98 98),Z261,Z261⟩,⟨(R Z1409 u89 89),(R (R Z7595 u83 83) u98 98),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2433 112),Z4923⟩,⟨⟨Z475,(R Z7208 u82 82),Z475,Z475⟩,⟨(R u32 Z1642 32),(R Z7783 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2962,Z5417⟩,⟨⟨Z694,(R Z7360 u98 98),Z694,Z694⟩,Z1993,Z3319,(R Z6080 u116 116)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7498 u82 82) u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2243 48),Z3613,Z6680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6796 u82 82) u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1203 32),(R (R Z7529 u82 82) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2314,Z3706⟩,⟨⟨Z310,(R (R Z7082 u82 82) u83 83),Z310,Z310⟩,⟨(R u96 Z1458 96),(R (R Z7693 u89 89) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u50 (R u49 Z2525 49) 50),Z5057⟩,⟨⟨Z531,(R Z7255 u98 98),Z531,Z531⟩,Z1765,Z3075,Z5706⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7405 u77 77) u82 82) u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2071 112),Z3427,(R Z6316 u77 77)⟩⟩,⟨⟨⟨Z154,(R (R Z6842 u98 98) u116 116),Z154,Z154⟩,⟨Z1307,(R Z7547 u82 82),Z1307,Z1307⟩,(R u48 Z2350 48),Z3830⟩,⟨⟨Z360,(R Z7129 u98 98),Z360,Z360⟩,⟨(R u32 Z1521 32),(R (R Z7735 u98 98) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u117 (R u113 Z2719 113) 117),Z5194⟩,⟨⟨(R Z564 u67 67),(R (R Z7301 u77 77) u116 116),(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1866 u98 98),(R u117 Z3146 117),Z5788⟩,⟨⟨(R u50 Z903 50),(R (R Z7442 u77 77) u89 89),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2146,Z3460,(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6935 u77 77) u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1368,(R Z7566 u82 82),Z1368,Z1368⟩,(R u112 Z2390 112),Z3880⟩,⟨⟨(R u1 Z420 1),(R Z7182 u116 116),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1577 32),(R (R Z7755 u98 98) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2807,Z5265⟩,⟨⟨Z630,(R Z7323 u83 83),Z630,Z630⟩,Z1931,Z3248,Z5871⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z7475 u77 77) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2217,Z3530,Z6604⟩⟩,⟨⟨⟨Z275,(R Z6991 u89 89),Z275,Z275⟩,⟨Z1413,(R Z7607 u83 83),Z1413,Z1413⟩,(R u112 Z2437 112),Z4927⟩,⟨⟨Z486,(R Z7214 u82 82),Z486,Z486⟩,⟨(R u96 Z1647 96),(R Z7803 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2993 u114 114) u121 121),Z5528⟩,⟨⟨(R Z720 u77 77),(R Z7371 u116 116),(R Z720 u77 77),(R Z720 u77 77)⟩,Z2010,Z3324,(R Z6112 u77 77)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7513 u82 82) u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u48 Z2259 48),Z3617,Z6712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6737 u89 89),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1159 21),(R (R Z7518 u82 82) u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u112 Z2275 112),Z3663⟩,⟨⟨Z283,Z7001,Z283,Z283⟩,⟨(R u32 Z1431 32),(R (R Z7612 u83 83) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2473 112),Z4932⟩,⟨⟨Z495,(R (R Z7238 u89 89) u98 98),Z495,Z495⟩,⟨(R u96 Z1653 96),Z7814,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2999,Z5557⟩,⟨⟨Z744,(R Z7383 u116 116),Z744,Z744⟩,Z2022,Z3331,(R Z6236 u77 77)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6802 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1218 32),(R Z7535 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2332,Z3758⟩,⟨⟨Z328,(R (R Z7089 u82 82) u116 116),Z328,Z328⟩,⟨(R u21 Z1484 21),(R (R Z7706 u89 89) u116 116),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u50 (R u49 Z2530 49) 50),Z5114⟩,⟨⟨Z539,Z7267,Z539,Z539⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3103 u116 116),Z5744⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7413 u77 77) u83 83) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2107 u33 33) u57 57),Z3437,(R Z6340 u77 77)⟩⟩,⟨⟨⟨Z184,(R Z6863 u116 116),Z184,Z184⟩,⟨Z1328,(R (R Z7553 u82 82) u116 116),Z1328,Z1328⟩,(R u48 Z2362 48),Z3863⟩,⟨⟨Z379,(R Z7136 u98 98),Z379,Z379⟩,⟨(R u32 Z1534 32),(R Z7741 u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u50 Z2747 50),Z5199⟩,⟨⟨Z591,(R (R Z7310 u82 82) u98 98),Z591,Z591⟩,(R (R Z1894 u33 33) u53 53),Z3181,Z5816⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z7448 u77 77) u98 98),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2168,Z3501,(R Z6528 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6951 u82 82),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1376,(R (R Z7588 u83 83) u98 98),Z1376,Z1376⟩,(R u48 Z2407 48),Z4858⟩,⟨⟨(R u65 Z434 65),(R (R Z7196 u77 77) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1601 96),(R Z7763 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2841,Z5274⟩,⟨⟨Z640,(R Z7349 u89 89),Z640,Z640⟩,(R Z1971 u98 98),(R u48 (R u32 Z3280 32) 48),(R Z5992 u98 98)⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2229,Z3559,Z6648⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R Z6758 u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u21 Z1164 21),(R (R Z7522 u82 82) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2285 112),Z3670⟩,⟨⟨(R Z295 u66 66),(R Z7054 u82 82),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z7622 u83 83) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2478 112),Z4936⟩,⟨⟨Z504,(R Z7247 u89 89),Z504,Z504⟩,⟨(R u96 Z1658 96),(R Z7833 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3035,Z5586⟩,⟨⟨Z749,Z7391,Z749,Z749⟩,(R u48 Z2038 48),Z3341,Z6264⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6808 u83 83) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1244 96),(R Z7539 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2343 u77 77),Z3821⟩,⟨⟨(R Z348 u67 67),(R Z7094 u82 82),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7712 u89 89) u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2645,Z5147⟩,⟨⟨Z545,(R Z7282 u116 116),Z545,Z545⟩,Z1821,Z3109,Z5750⟩,⟨⟨(R u50 Z896 50),(R (R Z7418 u77 77) u83 83),(R u50 Z896 50),(R u50 Z896 50)⟩,Z2116,Z3447,(R (R Z6362 u82 82) u98 98)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6891 u98 98),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1356 u89 89),(R Z7557 u82 82),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u112 Z2376 112),Z3870⟩,⟨⟨Z405,(R Z7152 u116 116),Z405,Z405⟩,⟨(R u96 Z1556 96),(R Z7747 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u50 Z2751 50),Z5225⟩,⟨⟨Z613,(R (R Z7314 u82 82) u116 116),Z613,Z613⟩,Z1901,Z3207,Z5859⟩,⟨⟨Z991,(R (R Z7455 u77 77) u116 116),Z991,Z991⟩,Z2185,Z3510,(R (R Z6546 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6956 u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1385,(R (R Z7592 u83 83) u98 98),Z1385,Z1385⟩,(R u112 Z2429 112),Z4904⟩,⟨⟨Z459,(R (R Z7205 u82 82) u98 98),Z459,Z459⟩,⟨(R u96 Z1608 96),(R Z7768 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2946,Z5381⟩,⟨⟨Z676,(R (R Z7356 u98 98) u116 116),Z676,Z676⟩,Z1977,(R u112 (R u96 Z3306 96) 112),Z6036⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R (R Z7495 u82 82) u83 83) u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2235,Z3566,(R Z6668 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6782 u77 77) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1197 u83 83) u85 85),(R (R Z7526 u82 82) u98 98),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2308,Z3701⟩,⟨⟨Z300,(R (R Z7068 u77 77) u82 82),Z300,Z300⟩,⟨(R u96 Z1452 96),(R (R Z7689 u89 89) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2487 112),Z5028⟩,⟨⟨Z512,(R (R Z7251 u98 98) u116 116),Z512,Z512⟩,(R u50 Z1729 50),(R Z3048 u121 121),Z5652⟩,⟨⟨(R Z774 u77 77),(R (R Z7402 u77 77) u82 82),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u48 Z2050 48),Z3393,Z6288⟩⟩,⟨⟨⟨Z141,(R Z6835 u89 89),Z141,Z141⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z7544 u82 82),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R Z2347 u77 77),Z3826⟩,⟨⟨Z356,(R Z7102 u83 83),Z356,Z356⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7732 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u117 (R u113 Z2712 113) 117),Z5191⟩,⟨⟨(R Z559 u67 67),(R (R Z7294 u77 77) u83 83),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1851,(R (R Z3131 u53 53) u57 57),Z5782⟩,⟨⟨Z900,(R (R Z7439 u77 77) u89 89),Z900,Z900⟩,(R (R Z2135 u97 97) u121 121),Z3454,(R (R Z6380 u82 82) u116 116)⟩⟩,⟨⟨⟨Z194,Z6914,Z194,Z194⟩,⟨Z1360,(R Z7562 u82 82),Z1360,Z1360⟩,(R u112 Z2387 112),Z3876⟩,⟨⟨(R u1 Z414 1),(R Z7162 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1573 32),(R Z7752 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2787,Z5247⟩,⟨⟨Z621,(R Z7318 u82 82),Z621,Z621⟩,(R Z1919 u97 97),Z3226,Z5866⟩,⟨⟨Z1005,(R Z7470 u77 77),Z1005,Z1005⟩,Z2205,Z3524,(R Z6568 u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z6965 u83 83) u116 116),Z262,Z262⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7596 u83 83) u98 98),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u112 Z2434 112),Z4924⟩,⟨⟨Z477,(R (R Z7209 u82 82) u116 116),Z477,Z477⟩,⟨(R u96 Z1643 96),Z7793,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2965,Z5480⟩,⟨⟨Z695,(R Z7361 u98 98),Z695,Z695⟩,Z1996,Z3320,Z6084⟩,⟨⟨(R u21 Z1102 21),(R (R Z7499 u82 82) u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2248 48),Z3614,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6798 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1209 32),(R (R Z7530 u82 82) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2315,Z3708⟩,⟨⟨Z320,(R (R Z7084 u82 82) u89 89),Z320,Z320⟩,⟨(R u21 Z1474 21),(R (R Z7694 u89 89) u98 98),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u50 (R u49 Z2526 49) 50),Z5060⟩,⟨⟨Z533,(R Z7256 u98 98),Z533,Z533⟩,(R (R Z1788 u33 33) u51 51),Z3077,Z5724⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7406 u77 77) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2073 112),Z3428,(R Z6320 u77 77)⟩⟩,⟨⟨⟨Z157,(R Z6846 u98 98),Z157,Z157⟩,⟨Z1315,(R Z7548 u82 82),Z1315,Z1315⟩,(R u48 Z2351 48),Z3854⟩,⟨⟨Z374,(R Z7130 u98 98),Z374,Z374⟩,⟨(R u32 Z1530 32),(R Z7736 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u117 (R u113 Z2724 113) 117),Z5195⟩,⟨⟨Z565,(R Z7302 u77 77),Z565,Z565⟩,(R Z1869 u116 116),(R u117 Z3151 117),Z5801⟩,⟨⟨(R Z904 u17 17),(R (R Z7444 u77 77) u98 98),(R Z904 u17 17),(R Z904 u17 17)⟩,Z2158,Z3462,(R Z6500 u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6945 u77 77),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1371,(R (R (R Z7578 u83 83) u89 89) u98 98),Z1371,Z1371⟩,Z2401,Z3881⟩,⟨⟨(R u1 Z421 1),(R (R Z7188 u77 77) u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1578 32),(R (R Z7756 u98 98) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2809 u51 51) u53 53),Z5267⟩,⟨⟨Z631,(R Z7324 u83 83),Z631,Z631⟩,Z1934,Z3260,Z5872⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z7478 u77 77) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2219,Z3531,(R Z6608 u116 116)⟩⟩,⟨⟨⟨Z276,(R Z6992 u98 98),Z276,Z276⟩,⟨(R u32 Z1414 32),(R Z7608 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2457 48),Z4928⟩,⟨⟨Z488,(R (R Z7217 u83 83) u98 98),Z488,Z488⟩,⟨(R u96 Z1648 96),(R Z7804 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2994 u114 114) u121 121),Z5531⟩,⟨⟨(R Z721 u77 77),Z7372,(R Z721 u77 77),(R Z721 u77 77)⟩,Z2015,Z3325,(R Z6120 u83 83)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7514 u82 82) u89 89),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u48 Z2261 48),Z3644,(R Z6717 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17914 ok17914)
