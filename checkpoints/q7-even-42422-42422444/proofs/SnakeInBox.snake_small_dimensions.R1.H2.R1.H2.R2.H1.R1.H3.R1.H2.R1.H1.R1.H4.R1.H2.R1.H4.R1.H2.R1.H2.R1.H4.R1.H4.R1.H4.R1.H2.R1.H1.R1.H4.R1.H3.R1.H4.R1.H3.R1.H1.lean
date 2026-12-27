import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s36142 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3293461) (lf 7453376426261984362564) (lf 1106053)) (node (lf 8191210140627843072142) (lf 6715371534432717832222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499769) (lf 1044923633766301710) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 8707908114877520871436) (lf 6376087631) (lf 6376087631))) (node (node (lf 5167620109) (lf 3293511) (lf 5167620109) (lf 5167620109)) (node (lf 101716168319113) (lf 9150422822457658785832) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 882795697723179044) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8707908115977032499214) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114910844559503) (lf 3383707) (lf 114910844559503) (lf 114910844559503)) (node (lf 16174686353) (lf 9371846811632964010042) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 1157555961956515948) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317645164718) (lf 8781451902290172985366) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7969714099905612644488) (lf 9372026936926361485336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622825) (lf 725156514947497992) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 8707908112678497615880) (lf 14967038151) (lf 14967038151)) (node (lf 8523833435) (lf 8781397866791225835556) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 9224444002425929318470) (lf 13355786375)) (node (lf 160532187676709) (lf 6863008537417445982238) (lf 160532187676709) (lf 160532187676709)) (node (lf 1450145) (lf 909815645347594260) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 7305586271203111387150) (lf 17114587295) (lf 17114587295))) (node (node (lf 774704907479523460) (lf 3539287) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124849165) (lf 9298239969427482083368) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 891803996489564198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 6125057704176870785044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516339658901) (lf 7379454313390888255504) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622771) (lf 9372080998813587701818) (lf 12416622771) (lf 12416622771)) (node (lf 8781650092566125297862) (lf 8559928836122088685576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818463007429755056) (lf 7231862351899992031258) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073885339) (lf 9150296715071022415900) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 1157536164036034568) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 7453151215494289850380) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 8781541981979301953572) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1188989886728962057) (lf 3408169) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1324087980348211239) (lf 8043699237328807100446) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907571875973) (lf 1157536164975558678) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810593) (lf 7305649321597894688782) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3195245) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 9371864819434403758126) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1157552659529269298) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 8781532965983954173972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 9371846788543219826704) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 8043708269816829296716) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 7305604282303086018568) (lf 16174948557) (lf 16174948557)) (node (lf 17114800359) (lf 7305712378589747757082) (lf 17114800359) (lf 17114800359))) (node (node (lf 85837127663781805736280084) (lf 8043591149838238384156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 1157515273583230988) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 6125057699778824273932) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099197104318) (lf 8781451911086266007590) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 7379481348182792060968) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 1157532866709061658) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 8707664921597154050062) (lf 1876165) (lf 1876165))) (node (node (lf 9346855575561) (lf 3408249) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 7896107283534492270646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 1157552660871446598) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 7231817313704694988822) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819742003801809030) (lf 6715371531134182948888) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7010591510958326464662) (lf 9372026971011221946454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777877) (lf 8707610875103090622472) (lf 1777877) (lf 1777877)) (node (lf 1693423836756377656) (lf 8560199061995336056858) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 52228882915343) (lf 8043681221830785957916) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 1157506477624295438) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 7231925394598193938444) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 7453367409167124955186) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 11074084997) (lf 3277079) (lf 8781560013969997512772) (lf 11074084997)) (node (lf 270361) (lf 8043537107742221467678) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 1157555955648282638) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 5682263785514463297550) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3162443) (lf 42334217707533) (lf 42334217707533)) (node (lf 6789194545579406164104) (lf 7896107275837910876200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 1157536165915082788) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803303) (lf 9224443971639603740686) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114910844559497) (lf 7379382255796850196496) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816619602099) (lf 8043708259921224646714) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 6051162634893771505672) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 7453376400973216923670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 725160912994074632) (lf 33539064487963) (lf 33539064487963)) (node (lf 14430036119) (lf 6051171644292049518604) (lf 14430036119) (lf 14430036119)) (node (lf 140204713140411) (lf 7453286336677250744356) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 9224434997425697816650) (lf 11208417415)) (node (lf 99517145063557) (lf 7600896314765679738910) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 1157555956050935828) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 6125012664882062114830) (lf 761945) (lf 761945))) (node (node (lf 918828892453707908) (lf 3375457) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443753096) (lf 1044926383820439590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 9224119715764967358484) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117110136316053) (lf 7379481334988652527632) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170917) (lf 9150512912042392404040) (lf 12148170917) (lf 12148170917)) (node (lf 7583965263) (lf 7305577260705321746440) (lf 7583965263) (lf 7583965263)) (node (lf 16711983317) (lf 8707601877799440515098) (lf 16711983317) (lf 16711983317))) (node (node (lf 981886983952629915) (lf 7379454319987958022172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 1157555955245629448) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 7453160222693544607756) (lf 14564368537) (lf 14564368537)) (node (lf 16980598973) (lf 8781559996377811468324) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 92919001325703) (lf 3391789) (lf 92919001325703) (lf 92919001325703)) (node (lf 161631833538599) (lf 9371873817837565493278) (lf 161631833538599) (lf 161631833538599)) (node (lf 954875284611965060) (lf 1157554856673509398) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105553) (lf 9224110705267177717774) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585039) (lf 9298086850338686091310) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947084) (lf 891820489163980868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8707754996888236507156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252047977422454807) (lf 9372080975723843518480) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 101717107957927) (lf 9372062994310682837068) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948497) (lf 9224065665972369047560) (lf 16174948497) (lf 16174948497)) (node (lf 16711999671) (lf 8781451904489196240922) (lf 16711999671) (lf 16711999671))) (node (node (lf 121506572230805) (lf 9371765730346996776988) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 882794047046451212) (lf 12685058221) (lf 12685058221)) (node (lf 14967070875) (lf 8560027917512914272268) (lf 14967070875) (lf 14967070875)) (node (lf 1056889) (lf 9224254833649393369126) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454317793297612932) (lf 3506497) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 9150368779262130241576) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 909815645750247450) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908967) (lf 7453367389375915655182) (lf 1908967) (lf 1908967))) (node (node (lf 44531361898505) (lf 3506553) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703085) (lf 9371864823832450269238) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1044946175029739594) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740299874350) (lf 8781343815899115896854) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 963870386419851398) (lf 7379472332187444281368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639541) (lf 9372081016405773746266) (lf 8120639541) (lf 8120639541)) (node (lf 14832803989) (lf 7453286321284087955464) (lf 14832803989) (lf 14832803989)) (node (lf 2040025) (lf 8707908122574102265882) (lf 2040025) (lf 2040025))) (node (node (lf 86440483642843358226989070) (lf 9371864809538799108124) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325111) (lf 1157509776159227918) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 8707664920497642422284) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 7453376416366379712562) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 13221601413) (lf 3424537) (lf 9224434994127162933316) (lf 13221601413)) (node (lf 1319065) (lf 8043555122140730982430) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 725164212334313492) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 7305577264003856629774) (lf 14967070927) (lf 14967070927))) (node (node (lf 112709673787525) (lf 3457357) (lf 112709673787525) (lf 112709673787525)) (node (lf 8560118009301034123400) (lf 9371846801737359360040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 1157554857613033508) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 6051225691885624573972) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 7379400270195359711248) (lf 1220629) (lf 1220629)) (node (lf 12483739827) (lf 8043735281518988918842) (lf 12483739827) (lf 12483739827)) (node (lf 113813078204559) (lf 8707493781512778776584) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 8707773012386257649686) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3959660571) (lf 6862900449926877265948) (lf 3959660571) (lf 3959660571)) (node (lf 11584834534455804051482) (lf 738678858701897736) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401625) (lf 7305550241306580729868) (lf 5973401625) (lf 5973401625)) (node (lf 139654890217658) (lf 9224173767756588924964) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 8855274911780210950174) (lf 125905692565637) (lf 125905692565637)) (node (lf 178125984563269) (lf 1157515274254319638) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 7453178238191565750286) (lf 1827037) (lf 1827037))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 12684992677) (lf 9372026947921477763116) (lf 12684992677) (lf 12684992677)) (node (lf 1486237360290627659) (lf 1125991177113255974) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 8560090972305744085012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 7379535378184181071888) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622741) (lf 9371909869724328706120) (lf 12416622741) (lf 12416622741)) (node (lf 7583965257) (lf 6051207670890045292552) (lf 7583965257) (lf 7583965257)) (node (lf 16980287669) (lf 7231871359099246788634) (lf 16980287669) (lf 16980287669))) (node (node (lf 15944730714125) (lf 9371720694350722990108) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 1157503178955145228) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 6567734521552385032204) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 9224416962136467374116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454789) (lf 3162419) (lf 92918464454789) (lf 92918464454789)) (node (lf 127004935774343) (lf 9150566932148176764958) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 1157562553255018518) (lf 1630279) (lf 1630279)) (node (lf 1884388) (lf 7453232281387094294542) (lf 1884388) (lf 1884388))) (node (node (lf 113811198697607) (lf 3375473) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819226791) (lf 9372062977818008420398) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1157552660737228868) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 8707773011286746021908) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 100615985504407) (lf 7379400274593406222360) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639143) (lf 9298140911126400680014) (lf 12416639143) (lf 12416639143)) (node (lf 1753300) (lf 7305649318299359805448) (lf 1753300) (lf 1753300)) (node (lf 17114521783) (lf 8707745992987516633114) (lf 17114521783) (lf 17114521783))) (node (node (lf 8117414157133615939732) (lf 7896044218846057807900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091053) (lf 1044923633632083980) (lf 16980091053) (lf 16980091053)) (node (lf 16846119067) (lf 6567788564747913576460) (lf 16846119067) (lf 16846119067)) (node (lf 2105593) (lf 8707773021182350671910) (lf 2105593) (lf 2105593)))) (node (node (node (lf 221197) (lf 3195205) (lf 221197) (lf 221197)) (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789254) (lf 1157554856941944858) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 7453376396575170412558) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 9150666024534118629430) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1157555959674814538) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 9224110709665224228886) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301641) (lf 7379535382582227583000) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 9372081032898448162936) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 7453367386077380771848) (lf 14295802005) (lf 14295802005)) (node (lf 16711884985) (lf 9224434971037418749978) (lf 16711884985) (lf 16711884985))) (node (node (lf 86441664369572614550765582) (lf 8855419025868775440412) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 801729253887852558) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 9224254819355742208012) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 9224263847445717893170) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 9224281872839343685702) (lf 7231862348606289805445)) (node (lf 1315079681447624741) (lf 9297942726354516951070) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 1157516373631746068) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 5682272792713718054926) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 1425580) (lf 9298086847040151207976) (lf 1425580) (lf 1425580)) (node (lf 128106595131529) (lf 1157562554194542628) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 7453178241490100633620) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801187861) (lf 6862900443329807499280) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608782356) (lf 9298140900131284402234) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131406606491847) (lf 6567680476157833232392) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464107210014928) (lf 9224416954439885979670) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107160603) (lf 7822131141761518780444) (lf 6107160603) (lf 6107160603)) (node (lf 16845873339) (lf 1157532865501102088) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 6051198665889813790732) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 8781532974780047196196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682362613892) (lf 7600959365160463040542) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840344261) (lf 882794047717539862) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 9224065669270903930894) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3211625) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906349229) (lf 8043618181331607306286) (lf 15906349229) (lf 15906349229)) (node (lf 14631403723) (lf 1157533967831318578) (lf 14631403723) (lf 14631403723)) (node (lf 1639371844329504812) (lf 7305793440084505690132) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954862087250813060) (lf 7896107262643771342864) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 9298239987019668127816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448521) (lf 6051225685288554807304) (lf 14027448521) (lf 14027448521)) (node (lf 138555109834932) (lf 8707610884998695272474) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 51129237069837) (lf 9297942725255005323292) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 1157507577001721868) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185290) (lf 8559982881516640485388) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 17114816751) (lf 7305712385186817523750) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 110512261111941) (lf 3391797) (lf 110512261111941) (lf 110512261111941)) (node (lf 1035927981128999046) (lf 9372026940224896368670) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167279687) (lf 1157516374034399258) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241445) (lf 7231925395697705566222) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040583343) (lf 9371864822732938641460) (lf 16040583343) (lf 16040583343)) (node (lf 130306960629963) (lf 1157562556342026308) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413527748780) (lf 8781695095570539806740) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782161559) (lf 7379409281792660979736) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388647) (lf 9372081009808703979598) (lf 12282388647) (lf 12282388647)) (node (lf 51132995510293) (lf 6567788562548890320904) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654621479094) (lf 8560181047596826542106) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 17044242358287) (lf 9297996768450533867548) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 1157555955514064908) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 8560036924712169029644) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9224416963235979001894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614427) (lf 3162439) (lf 614427) (lf 614427)) (node (lf 101716168335497) (lf 7379535391378320605224) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 1157562553523453978) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 9224263827654508593166) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3473789) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686313) (lf 7600959380553625829434) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330887) (lf 1157554862176436328) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407143362735) (lf 7305712376390724501526) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84122774184073) (lf 7896107267041817853976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 88520619204628) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 8560181037701221892104) (lf 1777879) (lf 1777879)) (node (lf 69827377979451) (lf 7305658340891777351716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7010483411371519295630) (lf 9298239962830412316700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 891801246435426318) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 8560199054298754662412) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 9224281861844227407922) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1097860) (lf 3326229) (lf 9224263857341322543172) (lf 1097860)) (node (lf 1318945) (lf 6862945487022662680606) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 1157552657113350158) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 9224416948942327840780) (lf 8523604059) (lf 8523604059))) (node (node (lf 5167751181) (lf 3342663) (lf 5167751181) (lf 5167751181)) (node (lf 128105521160357) (lf 7527172394363048755240) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 891802896977936420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 8781695092272004923406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 3408255) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 8043699252721969889338) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 1126029660020228204) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 9224173760060007530518) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7969822190145161576596) (lf 9372062965723380514840) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 1157502079175065608) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 9224416946743304585224) (lf 1827031) (lf 1827031)) (node (lf 8523833403) (lf 9224119724561060380708) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 8707908148962381332554) (lf 10134610055)) (node (lf 99517413531813) (lf 7379517371482252951582) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 1157552657516003348) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 7453160223793056235534) (lf 778333) (lf 778333))) (node (node (lf 918820095555379332) (lf 3359067) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59926403915789) (lf 9372026945722454507560) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1157533967026012198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 7453223277486374420500) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108525703317) (lf 7527028265980833103888) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996995733) (lf 9371864833728054919240) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191291231262545068174) (lf 9224011622776840503304) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007667) (lf 7305649328194964455450) (lf 1007667) (lf 1007667))) (node (node (lf 120409073901723) (lf 9297870667660967264284) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824091) (lf 1044923633363648520) (lf 12550824091) (lf 12550824091)) (node (lf 14564384921) (lf 8707529812508821061644) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 9224263839749136498724) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 84122371432583) (lf 3424553) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324087980348211239) (lf 9371864810638310735902) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377247941) (lf 1044923634303172630) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 7453223274187839537166) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 8043708253324154880046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 1157554858552557618) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 9224254823753788719124) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 9371864802941729341456) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680279) (lf 9371873843126332932172) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432081) (lf 7453178234893030866952) (lf 14027432081) (lf 14027432081)) (node (lf 17114800343) (lf 7453286331179692605466) (lf 17114800343) (lf 17114800343))) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 747686058225090572) (lf 12685107373) (lf 12685107373)) (node (lf 14832853147) (lf 6567779557548658819084) (lf 14832853147) (lf 14832853147)) (node (lf 2105473) (lf 9224173768856100552742) (lf 2105473) (lf 2105473)))) (node (node (node (lf 6198790635083801870468) (lf 3408193) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 7600842277067709333544) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 891801247240732698) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 8781451897892126474254) (lf 1876133) (lf 1876133))) (node (node (lf 26939175854093) (lf 3424633) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 8855337975369133785142) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 1157554859894734918) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 7305604289999667413014) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963857191877664902) (lf 7379454317788934766616) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655833) (lf 9372081014206750490710) (lf 3825655833) (lf 3825655833)) (node (lf 14564368533) (lf 9224119709167897591816) (lf 14564368533) (lf 14564368533)) (node (lf 13872528070709319761976) (lf 8707773014585280905242) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52231030431771) (lf 9150485866255372320796) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 725162012908371982) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 7305712370893166362636) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 8560172053591711318066) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221568645) (lf 3293463) (lf 9224281871739832057924) (lf 13221568645)) (node (lf 270353) (lf 8855193846986918133790) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 1125988427059118094) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 6124985643284297842702) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 8043681228427855724584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1044925284308811812) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 6567716511551922028564) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 5829873768000938803216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102266796671155) (lf 9150512904345811009594) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967695) (lf 6124949611188743929864) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184944) (lf 8560181045397803286550) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 2080612379) (lf 6420178592157042720796) (lf 2080612379) (lf 2080612379)) (node (lf 67624059232283) (lf 1157506477221642248) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761431) (lf 6124958620587021942796) (lf 1761431) (lf 1761431)) (node (lf 139105067032763) (lf 8560090981101837107236) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 9224444004624952574026) (lf 13355901063)) (node (lf 125906229469349) (lf 7822257243650597011486) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 1125988427461771284) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 6567734522651896659982) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582788) (lf 3408225) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 8043618180232095678508) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 1157552658723962918) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 7231925398996240449556) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516339626117) (lf 7379508356586416799760) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170901) (lf 9298086864632337252424) (lf 12148170901) (lf 12148170901)) (node (lf 5436465169) (lf 7453151213295266594824) (lf 5436465169) (lf 5436465169)) (node (lf 16711983285) (lf 8781388854094412939290) (lf 16711983285) (lf 16711983285))) (node (node (lf 119859250954395) (lf 8043537106642709839900) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 1125988426656464904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 8707538819708075819020) (lf 16711885001) (lf 16711885001)) (node (lf 16980484317) (lf 9224281854147646013476) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 110511187370119) (lf 3457325) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 8043735266125826129950) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878649892996) (lf 1071945232067444758) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1712289) (lf 6567788565847425204238) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3244399) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702695) (lf 9298140893534214635566) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 1157533969039278148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 8781541973183208931348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1252047979033067543) (lf 5829873772398985314328) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 101717107957911) (lf 9372081008709192351820) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602709) (lf 6125057697579801018376) (lf 14698602709) (lf 14698602709)) (node (lf 16711868599) (lf 7305793443383040573466) (lf 16711868599) (lf 16711868599))) (node (node (lf 121506572230797) (lf 7379535384781250838556) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 1157532865769537548) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 8707601870102859120652) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 7453376409769309945894) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7379454317793767399558) (lf 3522881) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 89464347826477860678565896) (lf 9297942731852075089960) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575865450695) (lf 1044923634571608090) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257863) (lf 8560172033800502018062) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3539321) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 9371873831031705026614) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1157552661139882058) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 6125057705276382412822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 9298276037806919712880) (lf 3825541145) (lf 3825541145)) (node (lf 1745093) (lf 8560090965708674318344) (lf 1745093) (lf 1745093)) (node (lf 2039993) (lf 8781695098869074690074) (lf 2039993) (lf 2039993))) (node (node (lf 86441664234464075638292494) (lf 8043708243428550230044) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 738678859104550926) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8781451896792614846476) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 8560181060790966075442) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 11074183301) (lf 3490073) (lf 9224444001326417690692) (lf 11074183301)) (node (lf 1319057) (lf 7379481342685233922078) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 738678859507204116) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 7453151216593801478158) (lf 17114587355) (lf 17114587355))) (node (node (lf 95118293082253) (lf 3490125) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034107016) (lf 9371864816135868874792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1071946882073083940) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 6125012668180596998164) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 7526974222785304559632) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8043744288718243676218) (lf 1482805) (lf 1482805)) (node (lf 131406606491851) (lf 9224002615577585745928) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074417) (lf 8781559988681230073878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6107144219) (lf 7379409283991684235292) (lf 6107144219) (lf 6107144219)) (node (lf 12685107379) (lf 747686057956655112) (lf 12685107379) (lf 12685107379)) (node (lf 8120901717) (lf 7453124193896525578252) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 7305793448880598712356) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 22541666230281) (lf 22541666230281)) (node (lf 810742502202318980) (lf 9150422816960100646942) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178126521434181) (lf 747686058896179222) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 8559982882616152113166) (lf 1827033) (lf 1827033))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 11611185293) (lf 9372080991117006307372) (lf 11611185293) (lf 11611185293)) (node (lf 120410416455883) (lf 1157562554328760358) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 8707664924895688933396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733705035423876) (lf 8043618164838932889616) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103915996881045) (lf 8855419050058031251528) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 6567716504954852261896) (lf 5436416017) (lf 5436416017)) (node (lf 15369674933) (lf 7305658335394219212826) (lf 15369674933) (lf 15369674933))) (node (node (lf 33537051025429) (lf 7379481341585722294300) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 725160913262510092) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 7231817308207136849932) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577404478) (lf 9224434976534976888868) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 110510650499205) (lf 3195187) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800968704134) (lf 9298140884738121613342) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 738678859909857306) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198828687) (lf 3408241) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745419407) (lf 9372080992216517935150) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849541) (lf 1157554859760517188) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366828) (lf 8781559987581718446100) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 118208171548823) (lf 8043483061248158040088) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639127) (lf 9371927887421373104206) (lf 12416639127) (lf 12416639127)) (node (lf 1786068) (lf 7453223270889304653832) (lf 1786068) (lf 1786068)) (node (lf 15503909047) (lf 8781532969282489057306) (lf 15503909047) (lf 15503909047))) (node (node (lf 8117414157133615939724) (lf 8043618171436002656284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 1157552656979132428) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 7231871351402665394188) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105585) (lf 8781559997477323096102) (lf 2105585) (lf 2105585)))) (node (node (node (lf 614413) (lf 3227973) (lf 614413) (lf 614413)) (node (lf 128104447402149) (lf 8855256902879259574312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865442438) (lf 1071945232335880218) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 8560181040999756775438) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 9372026953419035902006) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 1126010968322555978) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 7453232285785140805654) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210772) (lf 8043618169236979400728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 141296371245064) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9224443978236673507354) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 9150566931048665137180) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292319) (lf 1157522970298957838) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 8560199075189475590194) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9597689991) (lf 3440925) (lf 8707908146763358076998) (lf 9597689991)) (node (lf 1315079681447624741) (lf 6862999530218191224862) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 882794047583322132) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 6124994650483552600078) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3539285) (lf 112710479093893) (lf 112710479093893)) (node (lf 1523884) (lf 8855419032465845207080) (lf 1523884) (lf 1523884)) (node (lf 128107132035209) (lf 801732003941990438) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 8559982885914686996500) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1243022086335823893) (lf 7379409277394614468624) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11363464596172608667668) (lf 9371927876426256826426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609439662223) (lf 7231763262812585050120) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107210014896) (lf 9224443976037650251798) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738740763) (lf 7895918118056491204636) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325107) (lf 891801246032773128) (lf 12819325107) (lf 12819325107)) (node (lf 8120901657) (lf 6567707499954620760076) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 9224254832549881741348) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1188972293469110281) (lf 3260711) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1026919682631049348) (lf 7896107270340352737310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 891801246972297238) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 6125057700878335901710) (lf 1810649) (lf 1810649))) (node (node (lf 3154370575) (lf 3309929) (lf 3154370575) (lf 3154370575)) (node (lf 15906218125) (lf 7600959373956556062766) (lf 15906218125) (lf 15906218125)) (node (lf 14631420107) (lf 909824992068845618) (lf 14631420107) (lf 14631420107)) (node (lf 1639378441399271468) (lf 7453367392674450538516) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954862087519248516) (lf 8043681215233716191248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 6125012661583527231496) (lf 16174948559) (lf 16174948559)) (node (lf 136354744402100) (lf 8781397861293667696666) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 51129237020685) (lf 9371729701549977747484) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 725164211797442572) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 8707556834106585333772) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17114816703) (lf 7453286337776762372134) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92919001391241) (lf 3424565) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981531652230) (lf 9372080983420424912926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167328839) (lf 801729254693158938) (lf 179226167328839) (lf 179226167328839)) (node (lf 1941733) (lf 7305712371992677990414) (lf 1941733) (lf 1941733))) (node (node (lf 927837191354318991) (lf 3506545) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040452239) (lf 9372026952319524274228) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849485) (lf 909835987185123398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 9224416953340374351892) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 8043492068447412797464) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282388631) (lf 9372026969911710318676) (lf 12282388631) (lf 12282388631)) (node (lf 1531274456747122708) (lf 7231871349203642138632) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 136354878636214) (lf 8707755000186771390490) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 34636696870935) (lf 9371783744745506291740) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 1125988426924900364) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 8707610877302113878028) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9224434977634488516646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 128105521160359) (lf 7600896320263237877800) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 747687708901818404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8560199055398266290190) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 8043681238323460374586) (lf 11879686289) (lf 11879686289)) (node (lf 61028197523471) (lf 1157555961688080488) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 7453286328980669349910) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 119307280507017) (lf 8855337958876459368472) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 88520753422358) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 9224263824355973709832) (lf 14564384919) (lf 14564384919)) (node (lf 8389615707) (lf 7453232293481722200100) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191075032088930599054) (lf 9372026939125384740892) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516157) (lf 1157533965415399438) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 8707773006888699510796) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 8707908135768241799218) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 9463472261) (lf 3162391) (lf 8560199085085080240196) (lf 9463472261)) (node (lf 270367) (lf 7379454321087469649950) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 1062938032275816462) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 9224434963340837355532) (lf 6376087583) (lf 6376087583))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447385737) (lf 7600959370658021179432) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 1157533966891794468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 9224416950041839468558) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 9298077849736501100602) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300559) (lf 1157562559026380908) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712428351662) (lf 7453367393773962166294) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7969822190145161576584) (lf 9372080980121890029592) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 725157614459142152) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967038103) (lf 9224434961141814099976) (lf 14967038103) (lf 14967038103)) (node (lf 69827243499579) (lf 7231925407792333471780) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8781695125257353756746) (lf 11208351879)) (node (lf 95119098552453) (lf 8043600158137004769310) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105505) (lf 1062938032678469652) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 9224047654872394416142) (lf 778329) (lf 778329))) (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068316686594672459788) (lf 9372062974519473537064) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262138234951729288) (lf 909818394999078950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 8781388850795878055956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516071190661) (lf 7379472327789397770256) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058227) (lf 8043708267617806041160) (lf 12685058227) (lf 12685058227)) (node (lf 8781650092566125297806) (lf 6124985639985762959368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980582613) (lf 7453223280784909303834) (lf 16980582613) (lf 16980582613))) (node (node (lf 102265185861787) (lf 9371657643955939688476) (lf 102265185861787) (lf 102265185861787)) (node (lf 16845856947) (lf 1157552656710696968) (lf 16845856947) (lf 16845856947)) (node (lf 14564368585) (lf 6051207673089068548108) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025498287898684) (lf 8560199067492894195748) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 92918464454791) (lf 3457321) (lf 92918464454791) (lf 92918464454791)) (node (lf 161631296618535) (lf 8043708244528061857822) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111747289221) (lf 1157552657650221078) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 8560027918612425900046) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387271) (lf 3309933) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 8855364992568851546158) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1157555958064201778) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 7453376399873705295892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 8043708236831480463376) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 9298140910026889052236) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 8559982879317617229832) (lf 16174948553) (lf 16174948553)) (node (lf 17114800311) (lf 8560090975604278968346) (lf 17114800311) (lf 17114800311))) (node (node (lf 85837127663781805736230924) (lf 7379517370382741323804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 1157516373094875148) (lf 12685107357) (lf 12685107357)) (node (lf 14967070923) (lf 7305649320498383061004) (lf 14967070923) (lf 14967070923)) (node (lf 1056895) (lf 7453367402570055188518) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7379382255801213173892) (lf 3440961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 8043564134837543878696) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 1157533966220705818) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 9224173755661961019406) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3449251) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703087) (lf 9150485880549023481910) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 1157555959406379078) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740367253550) (lf 7453178242589612261398) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 963870386419859607) (lf 7527028270378879615000) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639543) (lf 9150666044325327929434) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 7231925392399170682888) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070709319761976) (lf 8781559990880253329434) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 34636696838159) (lf 9371846795140289593372) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1157507577135939598) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 7453286323483111211020) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 8707746006181656166450) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 10000375941) (lf 3326231) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 1319071) (lf 9150341752166807830558) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 1157562552718147598) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 6567707501054132387854) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720901) (lf 3293515) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560081976655523119240) (lf 8855337967672552390696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 1157552658589745188) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915945) (lf 7453160227091591118868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7674638256168252850312) (lf 6198808649475800924176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12215287987) (lf 9298086856935755857978) (lf 12215287987) (lf 12215287987)) (node (lf 122609439695047) (lf 6567671468958578475016) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 9224263832052555104278) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 32437673631771) (lf 6641539521041959993372) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450011) (lf 725162012505718792) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430036119) (lf 6567680478356856487948) (lf 14430036119) (lf 14430036119)) (node (lf 140204578660539) (lf 8707664933691781955620) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 9224435013918372233320) (lf 13356032135)) (node (lf 99517413499013) (lf 7896044219945569435678) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 725164212468531222) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 7231817309306648477710) (lf 729169) (lf 729169))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 9371864818334892130348) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 1157554857747251238) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 7305712375291212873748) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 7379517363785671557136) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 9371873840927309676616) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965261) (lf 8559955857719852957704) (lf 7583965261) (lf 7583965261)) (node (lf 16711852213) (lf 9224110711864247484442) (lf 16711852213) (lf 16711852213))) (node (node (lf 119859250970779) (lf 9371702679952213475356) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124085) (lf 1157562552315494408) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 6051225687487578062860) (lf 14564270233) (lf 14564270233)) (node (lf 16980484285) (lf 8707908128071660404772) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 110512261111943) (lf 3506477) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 8043744273325080887326) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276696404100) (lf 1157555956185153558) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9445732885817342951584) (lf 7231871352502177021966) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702671) (lf 9150666020136072118318) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082885) (lf 909834887673495620) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 9224263830953043476500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1252047979033116695) (lf 6198808653873847435288) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639155) (lf 8855419053356566134862) (lf 12416639155) (lf 12416639155)) (node (lf 14631485652) (lf 6567779555349635563528) (lf 14631485652) (lf 14631485652)) (node (lf 17114652887) (lf 7453367395972985421850) (lf 17114652887) (lf 17114652887))) (node (node (lf 103914386137229) (lf 7600896313666168111132) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 891801246301208588) (lf 16980091061) (lf 16980091061)) (node (lf 16846119115) (lf 8781388846397831544844) (lf 16846119115) (lf 16846119115)) (node (lf 2105599) (lf 9224263840848648126502) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 9371729708147047514152) (lf 97318121824421) (lf 97318121824421)) (node (lf 963883583378350214) (lf 1157552657918656538) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257831) (lf 8781532962685419290638) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703081) (lf 9371900852629469298742) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 1157554860163170378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 7453223278585886048278) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13745439023113) (lf 7379517368183718068248) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 9372063014101892137072) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 8781451894593591590920) (lf 14295802005) (lf 14295802005)) (node (lf 16712016089) (lf 9224416956638909235226) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664369572614550798358) (lf 8043735265026314502172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 747686058359308302) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 7453367388276404027404) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 8707755013380910923826) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 13221666949) (lf 3522841) (lf 8560199086184591867974) (lf 13221666949)) (node (lf 1351717) (lf 7600842271570151194654) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 1157515274120101908) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 8559955861018387841038) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 3359055) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791341) (lf 8855364989270316662824) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906181) (lf 1157555957124677668) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 7231817312605183361044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 8043483056850111528976) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 8855419042361449857082) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439694991) (lf 6051171642093026263048) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191877809) (lf 9224281846451064619030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 7526983236581629083676) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 801729253485199368) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 8559928838321111941132) (lf 5973385241) (lf 5973385241)) (node (lf 138555311210682) (lf 7453367401470543560740) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682631073957) (lf 9297996769550045495326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521466949) (lf 1157516373765963798) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 8707556835206096961550) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3539297) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218149) (lf 7379508373079091216430) (lf 15906218149) (lf 15906218149)) (node (lf 119860593524939) (lf 882803394304573490) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 8781451901190661357588) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848893111279748) (lf 7527172381168909221904) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685058213) (lf 9150566955237920948296) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 7453160220494521352200) (lf 7583965201) (lf 7583965201)) (node (lf 138555109966036) (lf 7453232287984164061210) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 51129237069845) (lf 7600842270470639566876) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 1157506477490077708) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 7305604284502109274124) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893577273406) (lf 9224443983734231646244) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 92919001325701) (lf 3277107) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035927981531660455) (lf 9371927861033094037534) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 1157515274522755098) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908965) (lf 8707610878401625505806) (lf 1908965) (lf 1908965))) (node (node (lf 783713206245908614) (lf 3441009) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040452263) (lf 9371765743541136310324) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 1157555959272161348) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 9224281845351552991252) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615582834823) (lf 6198817661073102192664) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292339) (lf 9150666037728258162766) (lf 12819292339) (lf 12819292339)) (node (lf 1786070) (lf 8781388844198808289288) (lf 1786070) (lf 1786070)) (node (lf 139654621610198) (lf 9224254827052323602458) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 8117414157133615890572) (lf 8855274910680699322396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 1157554856002420748) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 7305658327697637818380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 9224281855247157641254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221199) (lf 3293509) (lf 221199) (lf 221199)) (node (lf 97318121824393) (lf 9150404808059149271080) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 1157555956453589018) (lf 1646665) (lf 1646665)) (node (lf 1892551) (lf 8707754993589701623822) (lf 1892551) (lf 1892551))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 9372062982216054931510) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 1157562556744679498) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452495) (lf 9224119716864478986262) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252200188107210760) (lf 7527172385566955733016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 88519813898248) (lf 12416639129) (lf 12416639129)) (node (lf 1540282755513507862) (lf 9224254817156718952456) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 8523849851) (lf 6567788577942053109796) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014031999119) (lf 9298140883638609985564) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 882794047180668942) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 8707754992490189996044) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 8707773027779420438578) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 10134560903) (lf 3473693) (lf 9224416980828165046342) (lf 10134560903)) (node (lf 160531650773029) (lf 7379508364282998194206) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515681) (lf 1157532866306408468) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 6567716508253387145230) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (node (lf 1523886) (lf 9150566937645734903848) (lf 1523886) (lf 1523886)) (node (lf 128107668906121) (lf 1157522971909570598) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 8781343814799604269076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1243039678521868309) (lf 8043492064049366286352) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101716973740197) (lf 9150666026733141884986) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532684431) (lf 7305550239107557474312) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 6125057707475405668378) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6107389979) (lf 8043492070646436053020) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276699) (lf 1157533965012746248) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 7231790286609372577804) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227553884) (lf 7453376408669798318116) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1188989885655154697) (lf 3309863) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1368103) (lf 8043681222930297585694) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1157533965952270358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 6567779558648170446862) (lf 1810641) (lf 1810641))) (node (node (lf 5301854223) (lf 3342697) (lf 5301854223) (lf 5301854223)) (node (lf 97318390243469) (lf 8855337970971087274030) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1157536166854606898) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 8560172037099036901396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 9150485859658302554128) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 9372062992111659581512) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 6567734519353361776648) (lf 14027448465) (lf 14027448465)) (node (lf 138553767657652) (lf 9224119719063502241818) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 85835946946058649289785356) (lf 6862999529118679597084) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 1157509776025010188) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 8781343810401557757964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114718431) (lf 8560090982201348735014) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1157522971104264218) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 7453286324582622838798) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105872015) (lf 9372080995515052818484) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1157536168196784198) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 6051225692985136201750) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171532423) (lf 6420223625954293252120) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292327) (lf 9372062998708729348180) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429617172) (lf 7453232278088559411208) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139653413519542) (lf 8781541976481743814682) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 52228882915351) (lf 7527172387765978988572) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 1157562552583929868) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 8781397853597086302220) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9224443984833743274022) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1946296333) (lf 3227975) (lf 1946296333) (lf 1946296333)) (node (lf 128104447402121) (lf 8043618178033072422952) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 801730904430362660) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8707773007988211138574) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97316511015049) (lf 3539325) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686381) (lf 8855337977568157040698) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330831) (lf 1126027460996972648) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144046262788341966) (lf 8560090973405255712790) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 101715094446217) (lf 9371846792941266337816) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 141302814277665) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 8560199052099731406856) (lf 14564384967) (lf 14564384967)) (node (lf 8389615675) (lf 8560036937906308562980) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104918) (lf 9372062967922403770396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516153) (lf 909815644944941070) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 8781559983183671934988) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 8781695112063214223410) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 10000343173) (lf 3211543) (lf 8707773037675025088580) (lf 10000343173)) (node (lf 270365) (lf 7600815249972386922526) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 1157554856136638478) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 9224443970540092112908) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3490121) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104984289417) (lf 7822320299542938452008) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 909817295487451172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598065704) (lf 9224434964440348983310) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114910844559501) (lf 3539327) (lf 114910844559501) (lf 114910844559501)) (node (lf 1378133375436881971) (lf 9371864826031473524794) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405666967751) (lf 1157562559160598638) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 9224254824853300346902) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161560200) (lf 6198817663272125448220) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 1157503178686709768) (lf 1531963) (lf 1531963)) (node (lf 1761479) (lf 5682236762817187397644) (lf 1761479) (lf 1761479)) (node (lf 8255135803) (lf 7305712384087305895972) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 9224416983027188301898) (lf 13355835527)) (node (lf 125905692598437) (lf 9371765731446508404766) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 1157554856539291668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 6051225688587089690638) (lf 778321) (lf 778321))) (node (node (lf 918828892453732493) (lf 3318163) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11068532865974057410572) (lf 9372080988917983051816) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262142083443769480) (lf 1157536166049300518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 7453232284685629177876) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235077) (lf 9371720687753653223440) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 8855365006862502707272) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125265038) (lf 7231790284410349322248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980582581) (lf 8560027925209495666714) (lf 16980582581) (lf 16980582581))) (node (node (lf 119857371906203) (lf 6715371533333206204444) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001260109979) (lf 1157554855733985288) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 6567716507153875517452) (lf 16711885013) (lf 16711885013)) (node (lf 16980599021) (lf 8707773020082839044132) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 110510650499207) (lf 3375405) (lf 110510650499207) (lf 110510650499207)) (node (lf 161631833489447) (lf 8855364983772758523934) (lf 161631833489447) (lf 161631833489447)) (node (lf 1026937276964864197) (lf 1062938032812687382) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777825) (lf 8781388847497343172622) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049777679) (lf 9150512897748741242926) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1157562555134066738) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 8560181044298291658772) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252030385236410391) (lf 9372026932528314974224) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638307581975) (lf 9372026965513663807564) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 8781343808202534502408) (lf 14027399313) (lf 14027399313)) (node (lf 16711999703) (lf 8707664928194223816730) (lf 16711999703) (lf 16711999703))) (node (node (lf 86322065875085) (lf 8043600157037493141532) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 801729253753634828) (lf 16980091067) (lf 16980091067)) (node (lf 16846151899) (lf 7453223273088327909388) (lf 16846151899) (lf 16846151899)) (node (lf 1056893) (lf 8560172046994641551398) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379454313395251101828) (lf 3473729) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 8855220874082240544808) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211393151111) (lf 909811792090505242) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 7305793436785970806798) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 3473785) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 1157562556476244038) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648379043718479918) (lf 8559982887014198624278) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963870386017198214) (lf 7600815246673852039192) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639449) (lf 9372026973210245202010) (lf 3825639449) (lf 3825639449)) (node (lf 1810645) (lf 7305712368694143107080) (lf 1810645) (lf 1810645)) (node (lf 2040041) (lf 9224281848650087874586) (lf 2040041) (lf 2040041))) (node (node (lf 52228882882575) (lf 8043699236229295472668) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 725164211931660302) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 8560090967907697573900) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 8781532982476628590642) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 11074117765) (lf 3408153) (lf 9224416979728653418564) (lf 11074117765)) (node (lf 1319069) (lf 6862963501421172195358) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 725162013311025172) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 7231790287708884205582) (lf 14967070935) (lf 14967070935))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560118005452542083208) (lf 9298059825442386935848) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 1062939682818326564) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 9224047658170929299476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638256168252833928) (lf 6862891436130552741904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12483723443) (lf 9371873833230728282170) (lf 12483723443) (lf 12483723443)) (node (lf 131405532717255) (lf 7453115184498247565320) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 8560199059796312801302) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029859676187) (lf 6715326497336932417564) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949019) (lf 725164211529007112) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 7231763265011608305676) (lf 8120901719) (lf 8120901719)) (node (lf 139654890217690) (lf 8781451909986754379812) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 9224444021117626990696) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 8043618172535514284062) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 738678859641421846) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 7305604285601620901902) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 2080514063) (lf 3473761) (lf 2080514063) (lf 2080514063)) (node (lf 15906250925) (lf 8043708252224643252268) (lf 15906250925) (lf 15906250925)) (node (lf 6107537483) (lf 1157555957258895398) (lf 6107537483) (lf 6107537483)) (node (lf 68727060930637) (lf 7453286327881157722132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 9371765723749927010320) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622757) (lf 9371900862525073948744) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 9224038644374604775432) (lf 5436448785) (lf 5436448785)) (node (lf 16980418741) (lf 6567788572444494970906) (lf 16980418741) (lf 16980418741))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 725157614727577612) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 6125012663782550487052) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513899808129212) (lf 8781695104366632828964) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 84122371432581) (lf 3522861) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 8855419026968287068190) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276964839556) (lf 1125988427595989014) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 7305658328797149446158) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040468655) (lf 9372026949020989390894) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323595) (lf 1044942876494856260) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 8560199058696801173524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301511) (lf 6862891440528599253016) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 9150566958536455831630) (lf 101717107859607) (lf 101717107859607)) (node (lf 14631485652) (lf 7231862342004387381256) (lf 14631485652) (lf 14631485652)) (node (lf 17114652855) (lf 8560172040397571784730) (lf 17114652855) (lf 17114652855))) (node (node (lf 8117288054694580748428) (lf 7822257242551085383708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 909815644810723340) (lf 12684992669) (lf 12684992669)) (node (lf 14698504347) (lf 9224110704167666089996) (lf 14698504347) (lf 14698504347)) (node (lf 2105597) (lf 8560199068592405823526) (lf 2105597) (lf 2105597)))) (node (node (node (lf 122893) (lf 3178821) (lf 122893) (lf 122893)) (node (lf 101716168335525) (lf 7379508369780556333096) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035941177416278150) (lf 1062938033081122842) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958119) (lf 9224254820455253835790) (lf 1958119) (lf 1958119))) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 9371909859828724056118) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 1071967772794011722) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735759) (lf 8781388851895389683734) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 48929945346069) (lf 9371765728147973521432) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639513) (lf 9372081028500401651824) (lf 8120639513) (lf 8120639513)) (node (lf 1745045) (lf 9224173752363426136072) (lf 1745045) (lf 1745045)) (node (lf 16712016057) (lf 8781713113267584204826) (lf 16712016057) (lf 16712016057))) (node (node (lf 86441664369572614550798350) (lf 8043744272225569259548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 1157516373229092878) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 8707745985290935238668) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 8781541989675883348018) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 13221798021) (lf 3375389) (lf 8781560015069509140550) (lf 13221798021)) (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 747686058761961492) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9224038647673139658766) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 12483674284) (lf 9150512894450206359592) (lf 12483674284) (lf 12483674284)) (node (lf 119310502109321) (lf 1125990077601628196) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 7305604288900155785236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 9371648630159615164432) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 9150566947541339553850) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717199) (lf 6124958618387998687240) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057856689) (lf 8707908120375079010326) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 7600770212876601507868) (lf 3959676955) (lf 3959676955)) (node (lf 12685107355) (lf 882794046778015752) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 9224011624975863758860) (lf 8120901705) (lf 8120901705)) (node (lf 139654822838458) (lf 8560172045895129923620) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026915284316102788) (lf 9371783745845017919518) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747322053) (lf 801729254424723478) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 8781343811501069385742) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3178857) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992653) (lf 9371765740242601426990) (lf 12684992653) (lf 12684992653)) (node (lf 13826097355) (lf 891810593559330866) (lf 13826097355) (lf 13826097355)) (node (lf 1639378441600868428) (lf 9224173758960495902740) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 954862087519273109) (lf 7822320286348798918672) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12148056213) (lf 9371927884122838220872) (lf 12148056213) (lf 12148056213)) (node (lf 14027448525) (lf 9224047651573859532808) (lf 14027448525) (lf 14027448525)) (node (lf 138555109966004) (lf 8560036932408750424090) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 33537051025421) (lf 8043564128240474112028) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 725162012774154252) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 7453178237092054122508) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186097745982) (lf 7231925408891845099558) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110511187370117) (lf 3309875) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035923583082487942) (lf 9298239963929923944478) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179225630408775) (lf 747686059164614682) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241477) (lf 9224119712466432475150) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764486) (lf 3457393) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819226767) (lf 8043618184630142189620) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 1126007669787672644) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 8707908119275567382548) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118207768879239) (lf 6862900447727854010392) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 9372026966613175435342) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 9224110701968642834440) (lf 1744981) (lf 1744981)) (node (lf 139654621610166) (lf 7453376403172240179226) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 1071945231396356108) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7453232280287582666764) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614415) (lf 3342661) (lf 614415) (lf 614415)) (node (lf 128104984289447) (lf 9371765736944066543656) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 1125988427864424474) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892519) (lf 8781541969884674048014) (lf 1892519) (lf 1892519))) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686383) (lf 9372080996614564446262) (lf 16174686383) (lf 16174686383)) (node (lf 61028197556239) (lf 1062977066213671016) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 7231925400095752077334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054252200188107194376) (lf 7822320290746845429784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 88520082333708) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 7453376393276635529224) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979483) (lf 7231871364596804927524) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218043535) (lf 9371927859933582409756) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1157532865903755278) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9224263826554996965388) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 8781560004074392862770) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11208302727) (lf 3490077) (lf 9224434995226674561094) (lf 11208302727)) (node (lf 160532187643941) (lf 8043591150937750011934) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 1157533965818052628) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 7231799294908138962958) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 9298140890235679752232) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 882796797234806822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 9224065672569438814228) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1243039680132481045) (lf 6420223621556246741008) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 101716973740181) (lf 9372026955618059157562) (lf 101716973740181) (lf 101716973740181)) (node (lf 131406606491791) (lf 7453124191697502322696) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464106941382832) (lf 6567779565245240213530) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008792731) (lf 8855148809891132719132) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 909815644542287880) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 7305577262904345001996) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227553852) (lf 8560181053094384680996) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1188989886728896521) (lf 3326247) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 30239724216359) (lf 9371846796239801221150) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 909815645481811990) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 7231862345302922264590) (lf 2105565) (lf 2105565))) (node (node (lf 5301985295) (lf 3178861) (lf 5301985295) (lf 5301985295)) (node (lf 103915460010125) (lf 9150485876150976970798) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1044932980890206258) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 8707745989688981749780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 9298059812248247402512) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796951) (lf 9372081006510169096264) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 7231817306008113594376) (lf 14027432137) (lf 14027432137)) (node (lf 1135043460841767092) (lf 7231925402294775332890) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 85837127537679366701088780) (lf 7379508363183486566428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 738678858970333196) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 9224065668171392303116) (lf 14832853195) (lf 14832853195)) (node (lf 17114718399) (lf 8707664934791293583398) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663461) (lf 8043555127638289121320) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 882794047985975322) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 8560090969007209201678) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 8043618185729653817398) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1044943976006484038) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 6125012669280108625942) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 6641584554839210524696) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282290327) (lf 9372081013107238862932) (lf 12282290327) (lf 12282290327)) (node (lf 14564368581) (lf 8560036922513145774088) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 9224263834251578359834) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 7896107269240841109532) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 725160913396727822) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 9224119711366920847372) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 7305793456577180106802) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5167521805) (lf 3260743) (lf 5167521805) (lf 5167521805)) (node (lf 97318121808009) (lf 8855274917277769089064) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 1157522971775352868) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 9224281842053018107918) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686377) (lf 9150485882748046737466) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 1157562558757945448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788341934) (lf 8707664925995200561174) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 119307280490633) (lf 9371864807339775852568) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416524441) (lf 141303082745889) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 9224281838754483224584) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 8707610890496253411364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104910) (lf 9372080982320913285148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 1157536164438687758) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 9224281840953506480140) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 9224416969833048768562) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p36142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4436991270d5a1f343e88af515e62bdc3e1863f084a10648968a7706da0bb42318111183a1d9447088e30fb61f7447988d50e2218ac29a87a5125e0efc04b9124983b118c08887cd0fa22bd43228425083e165c2cd8ae712de061c88c80570005118e3e687d115ea44b453b836d0f9e449c57b87c32272307489e84630ec944ee3248425084644ea231c7c30f9e1f3457b87d115ea449c8968a7706da44e460e8aed0fa62bcc17686d10d5a1924322862d0b1e165c3888aef15ce235421b87dd0ca2210c231826b0062128289ec7cd0fa62bcc17687d115ea0db43e786d10da6449c35687c30c92109421188e311ce1f743ef88d5108a1c441358535006224bc89dc097021d44e62c985e10eca44de2ad90d711c1307689687d30f9e1b44369829f224e1f345768c1d0ade308a89ad12f086930763e68aed0fa212f43e787d30d5611d421b8c1d22670c4c39b4c1da262417c60e5131885a44be43b9079044144b63e987cf0da212f4369829f224e1f4412e87350e6e19442ab856b0626088c33487d8a257421c12347d9991a33443ec821890eb20c4419c8a710e91f6641987d9086944a63478650a24f1f343e88af50fa62bcc3e786490c8a19ec33f867d14ee2b9c32d86d30da21cd48918437093d20563f18814a24b07544e451238fa21f3c211841f0ca21cdc33c912184460a2a88fc3370e6d44762b88734a23710dc39a51198c8a109420f8183003a061a88bc41908221f5c1d5511599ce13cc68350598cc64162889c67108e544460f981a6a21f19243228011000a12a2886c8350fcf23b43f3510b8f9e1f34884c78f0ba21f5a840c83f21021162883c58908e544163918cc4a207196c880c7d30f9e1b4287fc2f904460a2260ac53f1829439631b87cd21c943f6208863703fd1b263648650a1f718bc3da88ff1151305621b84a0891314e43088c150912193425985a5089d43e61268288a1ef2f245e58426a1eb1a3c879c6970ca11c863e98720982b17ac2f6844e982730546098426a1e312cc29150ef90c6101a876c7090dcd122629c84890c9943ae25984eca1a71ed48698406a1d3088c14944898912148a873c4610005439637f8526a1c71f8c45a50e18ec6437e3ee88e2a17f42fc0de50dd91ea212286dc655089d436610785fb013e074a86bc8f5112d22c63f088b10c5d4356230802e9127179435a82a9099621344598892a1a7218447fc90111fd201e4778806a1a323d442c50cf852200b425350cd8fb623843b050cb8cae1132864c6770ca12f065e08bbf084d326664b8c99084d431e10890b50c8a109a862c1c50636206c861c8e510b543063298650a17f207c20387e110d1305e60b8c19084d42f6196826f047142ee2b58552a173198432850b786520c322d6c2110b5a061285ac211030907e610683ed03f142a61df90a8a16719bc32850b18ade154a857c7b90cde1d72856c90110b942ae1d2829c895b12b426350a98f8e17a420381c510c6429e47a8818a14b101c46b88d910cd428e2b68552a14323d4469509f8566028284ec6630ca12276480889ca1370cdc11d483b907642664668808a12f1f4c3e787cd15a62b3c3578ac0a12b192431f801d0006002c849c00509dd2a062118419002e00441614a7f8fa61f445408a790cfa29fa3ebc7cf0f9a1f5c848c3a50f2141fe83f8456a11f229c440508d8036035a845c2452113087c843d06b10691f663ec8876a10b1f6441f47d78fae08f43378bb0a10720fc22d90818fb2220a83fc881114e20f283ec00b000541ee009800295e31f4c3e886810d062bc23ebc7cf0f9a1f5c3c750798fb220ca839c7d30f9e41ca3eac7d51052088283ac7d30f9e41d23fec8ed0ff941de00e8002a0eb0ad4369507389aa1b42834c70904c611ec5465067858e0922831c3610ead1f5e11e87cf0f9a1e441d287d717613176008800297631f443e6841f08221d543ab858b06c11f5e3e787cd0f2217341d287d718ba01e465e47d78b9a1f3c3e68791074a1f5a428c64f0fa61f4432486450cd6128435547d7847a418483186ad070e419c834864f0fa21f3c39a87370aae152c2b5831320e61f5c1168299058a21443e887cd06761d62428c307049240ec42947d78c9e0e1c3248637084a108c2088237052a000c3eb8023004e006c0fe8521021e036a3ebc7d10f9a1d6419d830710a2214c3ea87d710de20dc12482c717fe2ec45fb84c3086941ce18983870fa21f3412e875906760c1c42990718fae20dc12350698c9e1f443e786490c7e41a4274906f8ad61cd2831c64f0fa61f3c8318ced0da641b615a9064a0d723b441450638c9e418a834c4230822003c15980a505320b840628002a0cf193c832c7d10f9e107c20c873720be0ce2831c7d30f9e01e40398c71177a0aec369506198ea01e4678505f8fa21f3c82ec56f0e6921564668854a0b703dc00d80d8a0b31f443e783290e6d22264448430a0af229c4464c899912098c6755055804e000a444c88920a723b443750518fa21f342c38754a09f15ac227504d8a961cd2825c0230005412600290478036000a822c4bf0869410e3e887cf0e6d41061848736a07f23bc43d4b4d96a61b7c5a6503d8b12155281dc8ef106d40e6279845aa06f1f4c3e682d50dfd40d63e887cf0f9a1d643aa83090c9e1cda819c3590cee1d5a818c45d093d) (ReplayFast.packedGroup 6 0x1f34211841f083243fc111803105860014497896f025229da497c07b0f9a1f4c57987d115ea1c2c573867d0b2e14c43e1836f0eca238c3ee8ad504121fd44e48093125e0bbc07a4ad580f61f343e98af30fa22bd43858ae70cfa165c3e78af70f86449489386af125e025c5744a77a232000a3eccab70aae1f343e98af30fa22bd43858ae70cfa165c23187cf15ee192431f8cf90d621abc5548ae915d613bc03d8097013e24bc4e4912706da0da453b8ad504461f62575c7cd0fa62bcc3e78af708c61f4457a870b15ce19f467c86af15d21ac45548ab70b2e1914212841f0ae22bac03d8097013e24bc4e4912706de2bba575c7cd0fa62bcc3e88af50e162b9c33e8c230f9e2bdc2318cf90d5e2ba43588aa90c8a18fc2128423083e106416181d513922bac577c96f15db454c0c34aeb842a1f343e98af30fa22bd43858ae70cfa165c3e1836f02261d9456a88e704461f7c53b884505da00e41354ab78f9a1f4c57987d115ea1c2c573867d08c61f3c57b8ab715d62a0455491410d6233e2575c66108992ade3e68aed228218fc32484630f9a1f3c57b87d315e61c2c573842b15d213bc03d87d115ea19f4211841f19f21ac45548097013a027c49789c9227a0db41b7836914ee25bc56a822305261cfe024800288571abc2158cd28e171f443e786490c8a1c2c018873f144e45242544a278fa21f3c33087348e7f1f343e98af30e7e2ba429687cf15ee1abc2f2870b00621f0c32486450c7e109420c8aef0852289c253867b22aa2adc49782ef0e22234c3ed888f099601ec04389c90ae2075255bc7cd0fa62bcc3e78af70e7e2ba4357870b0062118c32484250846043406280c7156e2bac38186e11a014556577843f0005289e577843f144e000a8a1c2b301492bbe3e687d315e61f3c57b873f15d21abc385803108c61924322842508461284513914315de043c5ea892f010e000c09689c895df2bbc8a1c70b0062191432484a1144e1f343e98af30f9e2bdc39f8ae90d5e118c212841f184e061c4b7816d189216240b34aef8e1600c43228649094244fc513c7cd0fa62bcc3e78af70e7e2ba4357870b0062118c31b84250846107c20c8411004e00ac2328201218e31245778a27028225ba39fc70b00621f4c3e886490c8a1cfc8a184370952452e42891478caa1a8a8a1c7cd0fa62bcc3e88af50e7e29dc33f836d0e1600c423187cf15ee1f0c32486450c7e109420f8aed0b2617843b288e10fb6225c8a386b1155244ec497803312de061c85a81110aba10a427784a1013a450a8a3c7cd0fa22bd43e98af30e7e29dc33f846319f2450632a91408e7f1c2c01886490c8a108c20f873f0cf612a42538291087645160168002a2831f443e787348e7f118c39f90f519f144fe00680028e7f1c2c01884630f9a1f4c57987cf15ee1924322863f0d62452c554913b125e1cfc27784a9094201ec04e809f0cf6272489387cd0fa22bd42c78aef08ca000a893c7cf0f9a2bdc1df85e90fa62bcc29a82ef04161f4457a87c3084a449a89ec7cf0f9a2bdc1df85e90fa62bcc29a82ef04161f4457a87c3084a164c893c76511c2238c3ed87dd10321fd445681c301e218bc0c481e1015a43f4513473f8f9a1f4c57987cf15ee1ac4554914b0e1600c43e88af50f86191431f8425083e1064214843715da164c2f0873f0cf61d9447087db112e1574088818712de0454893473f8f9e1f3457b84370fa210e43e98af30e1600c43588aa90846107c89e82928e17118c3e687d115ea1f4c57987cf15ee19243228423083e1c2c33d867f14ee44fc5d384a905261ac4357866515522ba411184370e7d016602c8002a27f1f343e98af30fa22bd4385867f14ee01640268002a27b088c39f470b88c61f343e88af50fa62bcc3e78af70c92191431f8425083e1c2c35886af15522ba48a59147228213bc03d8097013e24bc4e4820b05de17a41df913d0fe61f6c40c81c3038a044489f859b12de45148a9d0950305452e3e687d315e61f3c57b86b115521f4457a8645084a107c1b6836f06d2452c53b896f15aa43fc0c390b5024a00a400151478fa21f3c8a38ba52293195439a51478f9a1f4457a8aed0b261f3c57b87c30eca239c3ef884511c61f743fa87d315e61c2c3578ae90d622aa423186490c7e108c20c9147227a13bc1618439042a09ac39f822314ed44f603d8097125e082c89e470b88c61f343e88af50fa62bcc3e18ba719f2124424c91470e1623543ee88e32296452457685930ec945263e687d115ea118c5d3914b19f2124424c8cd319c611d42ab91490b1e454622c914f886645368298878a2970db41b78a7700c225ba8a4c463174e33e424884990f9a1f4c57991470e1623543ee88e30fa22bd43e187648e17118c3e687d315e61f0c324863f0c6e1c44385852d0a5214d436d8ae915d624bc27780f70a4d451e17682ef14ee017c49751458c921914212841f030e42d42508127228700ac001514188c61f343e98af30f9e2bdc21b8ae90d5e2e9c24c8cf8a27f062423187cd0fa22bd43e98af30f9e2bdc3e186490c7e109420c811103a227243b291250362238c35886af0fba2aa457487f509de025c49782ef227b14d407a44638cb6118a89cc2ef0a6a1c42896c3b90f49449e4e4809f03a944961df85e90eca1e944708c1d91ea23ca231c7d30f9e)) (q (ReplayFast.packedGroup 6 0x1f3c5a587d3168e1f0c3228425083e00c41a0800d030e25fc2cd836f02b6250c047808d155a27a4358912482b71f34212841f006219141a0800d030e25fc02c842303d6056c54982890cda00d48798b22868300c420f842303d61f340ad8a930512000488187cf16961f4c5a386490c7e109420c82c3021e2ab44a186b117aa021407089e9180e074c1698297033e03520adc03103d6440c3e687cf16961f4c5a386490c8a1094211841f0832056c161810f155a250c358803319222f544bf8217010a061c56c812b13d1056e3e8825d006201643e98011229501660f591030fa21f345a487d3168e108c20c805905862e64549867f02b6443c002808f16462e9401b894282b7056c3e887cd16921f4c5a38b99152619fc61181eb191a000c53b897f15d631141a0816d00362e92575c01d00522e941308caa86831f343e78b4b02b62bac3e88b490fa62d1c5cc8a930cfe000c1a08c6d07462c1c1d98a7712fe166c181836d0f8618dc21284110402290c1ed8765072242b446f434183d61f443e68b490fa62d1c5cc8a930cfe323431b842508220d020adc1eb0fa21f345a487d3168e2e64549867f191a440c02c841908460b0c31b842508220034001815b068306248508cab04c22e9400e801b212d056e1a081eb220601643e6841908460b0c006800302221f445a487d3168e2e64549867f16fa0bb41b6807b0f9e2d2c3e18637084a104463681c7074627a40518b07034a0efc85f83d70186118c0ad8200868307ac88180590f9a106421182c3001a000c08887d116921f4c5a38b99152619fc5be8c8d05da0db403d87cf16961f0c3248425218a06240e389e901460efc85f8341003e27221a0ccc1083e1044655826106822e94231801d06c143163e887cd16921f4c5a38b99152619fc6608c6d214232ac3eb911719fe0e3c58350a18fa21f345a487d3168e2e64549867f18da18dc21284110052009484bcc4503fa300c0ec8a42985300cc5d24aeb8fa21f345a487d3168e2e64549867f198207ac646841f0832308c19c8aea973307ac88180590832108c161841f05260a2c5a1c01f15e700140014aeb862e2b62135caeb0fe901660f591030f9a1f445a487cf16961f4c5a38423083e2ab43588cf90cfa19fc5918a93108a016414941eba2061f343e88b490f9e2d2c3e98b4704d6003c0f58a930cfe2bcc55682370d62196467c4af58cd21a8a579c2b304d5211e331823883d709ac03d82150f9a1f445a487cf16961f4c5a387c303d62c8c298867d108e2ab411182272085211e17486b1077a0aa438890a1109107ae3e681eb00be2bcc4a142c9804604320f5c26b001e01ec10a87d10f9a2d243e78b4b0c8a109420f8af3128607ac4f480a90bd20efc1118ad906d2211c08881130591211e10390c483d719242118425021a02b4135800f00f6085488187cd0f9e2d2c3e98b470f86191431f841f0832024c55682e90d620ef45bf8ba70552198c423884b04761f943ef8337104223e40c38c2703a21e944bf816d0312188c62481eb03e6290a579c0df04d6003c8a14aed880e2194575c7dd1087238c3b0426b842a440c3e887cd16921f3c5a587d3168e1924322863f084a108c20f841904d619ec33e867f16462a4c42089430416210c1128223044e2b641dc8aeb03aa27a457684a70522061c33c897f206e044c6148709184d2bb61b4803100c225fc2cd811302ee0c6c868880e95d71f443e68b4906d21f3c5a583b90fa62d1c33f8a930cfa2c8c088831b10b21f6c4078aeb006201844bf859b02ed2bae33d86490c8a12a42b8844e908b19243228423083e013486748438f9a1f445a487d3168e09ac33e8b230cfe2a4c420894322061f3c5a5863f084a106455686b117aa021433189e903aa0cdc009823a90831924212842300be043a135caeb15de1f345768ad90cb208543e88b490fa618fc2128419066e07544f48af315261aa4351866706da1f343e78b4b083218fc21281d513d20efc2f482070c8a107c422894304d600c401982c9830e25fa135c7d30f9a2d1c29a82ed0f9e2d2c3e18423082209ac42088430fb61f7447987f510ca23543d280f3080e1c3c05682c905c2425a422c7d30f9a2d1c17687d116921f0c32484250846043c018805d04d625fc422859b0fbe239c3b24af38f9a2bb456c8aeb22061f3c5a587d3168e19242128423044608a41428aad021e02ac4a14aef8cb21f4c3e8866d04e61a8a576c7d10f9e0c4c57586590e6d2bae331841922061f343e98b470f9e2d2c67c86b1155a1f445a487c30c7e109482c8cc10e6e08b41118337152607541b689e90bd20efc001911912fe166c3b288e10fb61c8c47987a095d3163c3b24ae788622b5643a821c95831f443e7865b0e6d2ade40c88f5101d2aa656080b91685235e3ef88d693930094086496f88461064001822d0d57001416140ab835e0a7c358808501562f52354c6ab0c9e1aa2442cb9d173211ec5d244858eca121447388d9110924be00780028fb3108c20f828b05221c2e004904688c72adc3e687d315e61f4457a870b15ce19f42cb853108c61f3c57b87c30c8a109420f87d90caa1cdc4978aa905d21ac41de871111a623543ed87dd11e6238c3d287650bd217941b789c915d225bc0978aec925f1f6432a87d10f9e1f4c38586a10e6e19b43558ab708c6) (q (ReplayFast.packedGroup 6 0x1914212841f0306044400180490096053c021801b15461aa44c18a59128e0db45be8c4518060bac0f281d9215231b40e389faa17f1ab43d250ad86de1d840bb88e9214322cc4094b998d022e62665cce119d613cc67d4c07804a000a5ecc15921692cbe1df81c492871f443e7865b223a2ab4597888592862214665847f19a12cbe60387cd0c8a1924250856f165d260e3e987cd17b219f44c14bd98fa61f345ec8b3aa12f108c20f90e8985319fc61450638fa61f3c32d86d298931f7c3fb414f8c8a18dc212841f0822053c85a801b0401301e3e885570f9e196c39a4ba7904207ba4bfc901104110ae00a90da824b10ac4bf8125000e000a5bfc35906192d763e887cd083e10441b086750b1a1d524a1c8850902250a556c6450c9212843e987d10f9e1954354911f152504965ae812482b71f4c3e787cd02b62ab45b74b5d8caa10ac3e887cf16631cdc39a81318262000a56cc7d10f9e0cac39b4ac1843221d643a843290a3043c4a34125885601648818851158204940014ac18fa21f3c39c89c9824e000a4c1c683154521463e887cf0846107c4288b3105252146324864509521f443e787cd0d6a21443578b71167e26140f5caa70cfa07aa428c6490c8a12a43e887cd19f2334c5d3848117b22cf2215c0590f9a19243228423083e25fc2158ad916ba2dfc25481211392214401682910d6a1abc67c8cd3174e32b413284811521214621589c902422dfc4bf8ad916ba0164211841f1306214419b82929393196c4e4498392fe2b645bf842b02422d7402c8423083e2b0442882930522094484e48518c92191425487cd0d6a2144357898319f22f6633f8a9082431f443e7812302421ce25ccc03717492dfe554842a96bb1f3c3e686490c8a1094211841f16ba009c015810d216a25244c28aa916e71f3c3e687d116e21f4c5b786490c8a12a459f867d006a2e925aec7cf0f9a1f445b887d316de192432284a11552260c59f4ad98fa21f3420f8411003e007456c864f20c62bae3e887cf065615bc39c4ad9885627263e887cf0e6e04bc39a442b92fe01643e987d10f9e1f342158b6f16e227fc29682070bce2bac010801d00362724553836d0cfe11e432a8ad888f31f3c3e68637082210941008a5b0fa22dc43e186490c8a127c6018cd119c2311459f81e708f22d1e317876521be22b256cc9c915d62d1c3e787cd0fa610ac5b7800100b21f4421184190d52011c02580a302661b44161832b15b22ab63598ab293932bac5a3801b0042007c3e787cd085627fc3e98b6f000201643e886490c6e108c20f84110516272402686550d422ab44a48667010e0b842938bd916932b4c3708b58968f000419b86630266012411c4aeb885625fc3e887cf15d62cc619b8b238cc61cda575c00100b22c1c051910315d52c1e3e787cd0fa22dc43e98b6f0c9219142128423139204345538027018a031c33f84a115a61c0c5ac86a90dc233ea575c7cf0f9a1f4c5b78649084a108c20c810f0586252455980890d662f52215c97f000201643e987d10f9a192432284250846107c20c84110ade04d409d8aeb066e0cac59190c7051200ac011815702aa1284086846322822c1c8818b6d167a10ac5ae4b238002016421184190086028c8818ad90586056e3e987cd02b52c1e322864909421f4c3e68365160e22144c18aa3006e251a583c7d30f9a1f0c59d8a9113ca2cc4357867f0b1e4492575c423083e1064208801f0052431a4c1c67d110a33444a1c47d19c121463e987d10c8a192425086a90f9a2cf44c18aa50072221235ac7d30fa21aa43e68b6d13022a8c59d868303d700e45d2415b8d5e1ad455840598fa61f443e781eb00b2056c0558655128625fc0018aad0d521a8c42887370e6a011c09780a2955b27240518aa98caa1f443e79141025e1cda549c7d30fa219243228423083e0a24250866d0d4125fe2b88a2692872a4c055807b00b219ec0f587d10f9a2d243e98b470f86192431b8423083e2bac88c897f0412166c3b288e30fba1fd446a8aad1392250c177853501ea03c43878031015a1b6c144802d049a149c5544aeb82b6000a549c7cd02b61f445a4836d15262bac00149c98c921094211841f008a27241444af58eca216447a88e095d71f443e68b490c8a107c1b7836512fe118c024815521692ab602c87d30fa2195457a4a4391a210c24f4c4990895236e21a88d190ea087a3fdc3090a9606b2055c15b00b219ec0f591030f9a1f3c5a587d3168e1f0c31f8637084a108c20c841105862ab417486b1077a2dfc3fd8943015614d44f4871103a6234446d818900061f943f0885d0ff22bac018801d00362b640798c4904020c0c1d18a43160e07941c84aeb82b607ac88187d30f9a2d1c3e78b4b0832108c1618aad0d621fec4a1800317aa324420f8ba701c2301c0128289195a09845494ad99986107c208801f003a32b41b08c49068a118a3fdc42302b61924212810f208e042a3f1c2d304ad056e02c81eb22061f343e78b4b0fa62d1c3e8863f084a108c20c815b0fc60b0c55686b117aa2e9c00381d513d202144a1805100a61aa23f1c15b00b219ec88187d10f9a2d243e78b4b0fa62d1c3e18645084a107c03d8005001a2e9c5b981870d6225fc556859b06de023c3b2894311d60bbc29a80f506831f8c3fd415b80b219ec3e887cd1692) (ReplayFast.packedGroup 6 0x260a34bc369040e166c089817289f31f443e6903288571f3c3e687d316de17a42f089fb025e2d6a1c8c7d10f9e41ba126c8e51021025612680950f9a1f4c5be86490c8a19dc0018c5d001e001482884a116761ad44428655152509464328406849b093404a8002849b1f4c5be87d10c921914211841f001e001400882890d6a443c250866b228d02563e687d316fa26041268251004e008c06280c716ae1c0c04a8c3d189a13cc6208299012e12da04ac7cd0fa609345be898104a2030c52c80c716ae182c0628acf07ca009c00d802521e619ec01180ad012a1f445b6836f0b36082403d87cf16de1f0c31f8425083e1064208813f08c61d8c1b088df11c21f943ed8821103207bc0c481d113f617a40c68b2f163e044c1848ada84a31f343e887d316da0dbc2cd87c30c9218dc2128423083e1044086801d003e011c022820113061aa452c8c45180604fc0f281d908c631b43b1836111be1f9442e83030f9e1f343e98b6f07462c7c1d98390849b1f343e987d1084610444a38697049a00c400d801f009a2cec29982510cf610ac56782e10cce1954350442b8f9a1f4c3e88b6d16fa26041b7859b041201ec3e182e3219e03d2128c7cd0fa6251c34b824d009a2cec299801f0062108c20f828b042a1f343e98b7d1302082403d87cf16de0acc55883bd05ce0a9407a884911ea1fca126c6970f9a1f4c4a38b7d13021924211841f08ca10ac59d80350a662e9c87090e705222214126825121ca13e2873c7d30fa21f34211841f0cce1a8432c90f90dfd43865c38b9d0fa61f3432486370a4e2ea427d8b56974f1f4c3e88423083e00943ec82890cb21f7e33486a088571a5c21587cd0fa6251c04a87d116da2df44c0836f0b3608243e1863f084a107c20c88450cf61f7c056802521ce2d5c295911f159e033452c860b21c20ffc1738ab121fe2b6c089876513f6237c0e887e503122e9a870c7cd0fa62df44c0820900f6438288fc7cd0fa62df44c0820900f60b8c870d0e101e1439e3ef80ad0d2e211433d87cd0fa62df44c0894708561f445b6836f0b36082403d87c3019e034452c8acf07ca0b8c87080f101de189c0b681f110421f9446f8764a1c31f343e887d316da0dbc2cd87c3219f43843fa47df8f9a1f4c5be8981128e1a5c23286450c921284422868f000218dc211841f219e13e429190e509ae093405282b3051113e634b87cd0fa6251c3e88b6d16fa26042cd820900f61f3c5b787c316ae4344567870301720b8c6048bfb01e213e427987f717fe1f7c26b88af00b2179431750d18fa61f342118411049a1bf4170446580021f4c3e687d10c6e1094211841f082200ac013802d04020a441448a590cd6196423286a116c2439c0a08b57016e2f9234bc7cd0fa6251c0008b7d1302082403d8aa300660bac34b86b521a21f743fa80f501de14ac0568b5721ce433a868c0330f9a1f443e98b6d06de166c10487c30c92191440888e302ea04f45548af5094d2aa600087d30f9a18dc212841121ce009c5ab8b87040202dc52c46978f9a1f4c4a38aa305d62df44c0803300021f445b6836f0b36082403d87c300360084036869704d709ac07a46978f9a1f4c3e886490c8a18dc297852b00b22d5c291852709ae127c333914688571f343e98947012a00043e88b6d16fa26041b7859b04121f0c32486450c6e10ac554852f0a5614cc02c8b571676439c34b8aa3006605dc5c5881300361f8429188e909ae2bd424f46978002439c3e787d10c8a01344228c150d2e1cd2215c0950f9a1f443e98b6d16fa26041b7859b04121f0c211841f05c60bac1738acf15462ac4126842b02ee204c3f088e905660a2c57ac67b0ec52aa63e687d3128e02543e88b6d16fa26041b7859b00f6108c20f9137006200d40198b3b1546211433d8aa9051210ac55887cf0f9a1f4c5b783bd042a1f445b68b7d13020dbc2cd807b0f861d9447087db10920a92215c031083e108c3e687d300662a8c5548289042a00d459d88450cf61f445b6836f0b361f0c21590ff15b62bd418d4aa98fa61f3431b842508220094014824d17c2080456780b514b110ae3e787cd0fa62dbc31f8425083e10641df83b9076627ec56d8b1f03a243fc0cf8025049a29645f080b5159d02563e687d10fa62db45be898106de166c03d87cf16de107c20c8111012a100c1df83b9077a27ec56d8ab1038e04bc86c809300b2251c2979137006200d40198b3b1546211487f822308561a5c0168a92812b04443e687d10fa62db45be898106de166c03d87cf16de1f0c21290d10c5617a42f289fb00b2071c04f80951562251c1738aa921fa296488f87650cf644dc01a8033167621145515137841205dc07a9127902223943fa511f8412238c47487dd0fc21fd4432881301e2101c0f281729553009c00d8025155243ce32486450846107c14884a70d6943a6324863f024a417c32d866109d1436e2db8b66a1a31f343e981110fa22db45be898106de166c3e1856f0ec244dc5ad44658fa61f3432484250846119c010846516ae043459d8947006a02dc5c350cf8f9a1f4c3248423084a04344a386450c6e14ac299852f16ae2cec02c852309ae12825bec7cd0fa22df4867815502ae1d62867c003218b1914212841f001a00140c34b7d8846107c20c8411218e001403d87d30f9a1f3c5b787d116da)))) (q (q (ReplayFast.packedGroup 6 0x22ac0bb862f006203ac42840e78f9a1f4c208863700b604f421281fd14b218140c787cf16de0efc2f48207012a1f0c32486450c7e107c20c81830222070440b881f024a1f943f088a311f616f43d287730efe1ab458f84ef0756198456c40e380b604f43e787cd0fa62dbc1df85e9040e02543e186490c8a18fc212841f01ce10ec4c081830222070440f81250fc223ec07187a488771f343e987d116da166c07387cf16de0efc2f4820707222d6c08a81c110361f7444c855a87231f343e984110c6e016c09e842503fa29640a0854b16c1054686688f281cb1f4c3e68015001610ec2228b3b16b603940a842a58cb203a6334865081cf1f343e984110c6e016c09e842503fa062c52c40e38d5a13bc033c6610721016e3e787cd0fa62dbc1df85e90f86016c3ed88f3217e038c02d87db103202543e987cd0c9218fc27780671772425407480e716b610dc59d4067854a1f343e980950832108c03382c3156219240718425010a0a8c4a38c31212a043a152c7cd0fa6016c3ed88f30f9e2dbc1df85e90f861e92071c067012a1f4c3e684230832016488182c31562056c0458bd480cf016c3ed88f30f9e1f343e98b6f077e17a43e190bf00ce038c02d87db112e1f3c3e687d316de17a404a87d116da1924322863f084a107c15284ef085210dc5ad85930aba044408a915313010a9603380e30012016415280e30012025483b8bb8854b1f4c3e68087128e011c001406781c6002402d87db11e61f3c3e687d316de0efc2f480950fa21f0c324863f00ce1e94356858f09de01640ad873904460a922c7c6650899131e27681e982b60162033c0e300121f343e9806702220a940f48adb022629dc4c042a581c600243e987cd0fa22db44c186a920ee31120f4c0e30012085402d87db10921f343e982231562411c3e787cd0fa62dbc1df80950c921094211810b128e021417382a482f3162c1ad875880cf038c3248423084a02543e687d30f9e2dbc2f4820700b61f6c40c8b2f0fa22db41df8859042a054c56d8067128e042c38580e282b3002400140678fa61f3406f808500ce2ac20a9c3690635019e004822300ce01b4094911881c71f4c3e6805b0fb603a45ad86490846109404a810f128e23cc40c87cf16de0efc2f487c30c8a107c3d286ad02a604440c3898102262b6c0ac80e3095210dc02c808702b62e0c1118033154505663e687d3084a107c3228111030e26040898adb0c92108c04a810f128e2cec35a80e70446021455841538f9a1f4c3248423084a025408789470f9e2dbc2f482070c7e2cbc04380ab09de10dc59d857102a31f343e986490846109404a810f128e191420f8187171600d44c040e98f9a1f4c3248423084a0254087894711e6225c40c87cf16de0efc2f482070fa22db43e1863f0b261e9435680e5165e1574043842909de02aa072c7d30f9a1914212841f0222045407240e78f9a1f4c3248423084a025408789470f9e2dbc1df85e9040e191420f81c51706044401a80e5830e2602071caef0f9a1f4c3248423084a0254087894700b61f6c44788190f9e2dbc1df85e9040e18fc31b80e3085210dc02c80870a5e070c5e284c703121f5c2558bdd0baa436a071c65915de1f343e986490846109404a810f128e016c3ed88f310321f3c5b783bf0bd21f443e186450c7e128433586a301c602140438ab10156088c2778adb0d5a44b2071c2070c8a109420f8bb9038a00ac08881870b1241645ae816680b71f3c3e687d316de0efc10380950fa22db43e186490c8a1094211880f11c2038c56d805b1302166c1b7817502e600c408a810f16b6251c019803515462cec072821504462ac404280e715ea12a2073c2e7085210dc02c852f112503963e18423083e2bd4149405b8f9a1f4c0718adb11c21f445b68645084a108c20f84190822016c0c190c7000e04a45ad859301ca0db439f8aa281cb1f343e887d310222db202dc8e1012a1f343e887d316da1f0c32484250846039c5b0858f01ca251c08787f300b62a8c1b6876281cb1f343e887d316da039c5b0858f1156208c3e78b6f0bd2081c04a87c302b20ff41b683651546118c0a9815102f22964304862f03e203a40728b8282b31f343e980e716c223843e687d10fa62db42c7881082a7109420f8645030e446409340e78f9a1f4c0718adb11c2218c3e78b6f077e081c04a87d116da1f0c32484250846054c0ac815714b2118c1b283e1080e039c0bc8129021e2d6c4a3859305d60b9c3b28aa3156219ec84b40e78f9a1f4c4118207012a1f445b686490c8a1094211841f030e039c34b894700b6042c3f986a9015a308c5e981b103d11a5e3e987cd05d62a8c093c0550005039e3e987cd00ba01844a382eb1545038e4318823101e1f3c3e687d316de0efc10380950fa22db43e18649084a108c1b4869713022174312858f0b26165c5b08b5b1676049c0a9815914b2118c1f0840703e202b4085894701c6039a093c645084a108c20f84190822060c86381270096000a071c7d30f9a191420f83ff05d6038c55181f100c229640a990b481cf1f343e987d116da21742cb8b3b0b1e2d84312880f0d2e26041b4886310461f3c5b783bf040e02543e18bb902a6056452c846307c2101c0f882eb01ce2a8c0308b8290bb1f343e987d116da0da447088118f861d823f9c05b00ba) (ReplayFast.packedGroup 6 0x12f422286ad035e04ac6558159047e26ea0d7c05b0fa21f3c3e687c3154a26b45538a6d040e17a41df82e50fe61e9460e88628257016c3e887cd0cfe1a044fe8ad1035e06c411f8c188157192431f90630256056c0558151888a13ba095c63f083210940e9805b0fa21f340a8812b19f1032631f8419084a074c02d87d30fa21f3c3e687c30876131c36b8059024a14b40ad815117aa32444fe89ff1362032415085e505d2245c2ae87a48b7b016c3eb85bd0fba1f6c26344658c9218fc23247db8fa61f3c32786790cd619c436987da8fbb1f5c21d86790cd632ac33d805b0fae1f443e783190e6a1cdc0f4863f083210940e987cd0846107c208867922462f140988c17036204aa3edccaf19561ad63848cac8b7b1dcc092839100b60164296863f083210940e987d30fa21f3c3e687c30dae056c0a88bd513fa27fc4d880c90bca1e7417489170abb23cc3ed88d30e2219fc33e89ad108227920f4c6490c7e15743eb8c590cf21944330865b063213bc0f48c708abb10ac20c8411075641642ae805901ce440c0ad8c708abb104420c842b0756416462a87d10f9e12f4263864f0cf219ac39b873518b231b4189855704c6000c22288db18c1131e324863f0876119683190b909dd10ee18c8650824304844fb89db03362692090c121146e063c58d442b85360e4604a831988461064331865b058507063e787cd0f2106be211841f083210445e59131178105665e98c6d0362308a0a9c511097505466388bd50362309a097d0a50e2104ae4fe867f135904860ca818d14a9039e211841922060b0a071c0c9122e022c49340c9810e02244d840958cea194202dc7cd0fa21f4c5b68419012a18fc212805b13f6075408881211302082406480310f86166c85640c9819202543e687d300b627ec20c863f084a07543e787d10c92048407180e70e7215c4277812b1285039e3e687d300b627ec20c80950c7e10940ea80e30242039c095c0030f9a1f4c4c086490846109404a810f128e11940158aa30d6a00cc55440e78fa61f3420c80950c7e109402d89fb03aa04bc5ad842b01c61f445b6812113020dbc2cd80c902221f0c3248645128613bc21486610aba113444b84a70fb619ec470876481c71f443e7812b025a1ce2064c7cd0fa6109404a863f0832016c4fd812503a9016e04a87cd0fa619242128423083e1064208805b027a038c08790c7128e26040648059010e2e0c0b681251769039636b815b17a903263248095019218fc27686ad0f9a1f443e98b6d0846104420c841f00b604f407190c713020dbc2cd87cf16de0efc2f487c302a1038e06487cf0f9a1f4c5b783bf0bd202543e88b6d0f86192431f803101c62d6c07389810b360dbc07280ab035e13b2072c2070f9e1f343e98b6f0bd20efc01880e316b603940a981c3012a192421284230832021c04589471562042c00d81c102b20b0a0e0c7cd0fa61f3c5b785e9077e00c40718b5b01ce26043e88b6d0b360dbc3e181af8d5a05460a887a482a720643ed88e10f9a1f4c01880e316b6039c4c087d116da166c1b7881081cf0394064805b027a1f3c3e687d316de0efc2f48207012a1f445b687c30c92191431f84250846107c20c81830252044456d81c11036207c3ee87e110b623ec0a987a5042a1ab416184c681cb032402d813d0fa61f343228637084a107c208818903fa29640c78b6707222604874818281c7032402d813d0f9e1f343e98b6f077e17a43e88b6d0f86191431f8637084a107c208859301c606240fe8a59031e2d9c2ea87730f4223dc3ee88990ab6044408a80e681c71f343e887d316da164c3e78b6f0192016c09e83bf0bd2081c04a86490c8a18fc212841f01c626040c181110382206c3ee88990aba10a4275812481c7164c103836f022a05dc55b81c08193038c3e987cd0192173c5b340c981c6016c09e87cf0f9a1f4c5b783bf035e1f445b687c30c6e1094211841f083210442d8843b0c4a189c300860516ae296410080ad0192034c0678511128e2b3c17181ab0006039418184f90b7a431c4c090f306de19ec33487630eae238418487db15b6216408983188b7b016c09e82070f9a1f443e98b6d0f861914212841f0062001c07981830fea26043ee836f108503963e987cd0876016c09e86370c022d5c20884250c0a296410080d30b620a6425c80e50d9a41b221dc7cf0f9a1f4c5b7843b163e1dfc2de443b8b62038c1d1843a81cb18dc02d813d0822109407181af034e080404a86490c7e12e425d84ef019e0394001443b81c6062402d813d035e025431b84250846106420884bb09721f9421d81a70402034c06785110532000c009800712860b0a3f9c36507be101a21dc05b027a02543e987cd0c8a109420f8183176a10ec4c047e580b604f404a87d30f9a1924322863f084a107c20c811103062604089811515b62d6c19c866320ea1cfe2b584ee8d2f107c208867706c116f6071818909561f3c3e687d316de0efc2f487c30b7a228c3f288f10f41039e0c1898081c712ac02d813d012a1f4c3e787cd0c6e109420881fd14b2038c5b3818f0c0a2ef40738981027e118c21d811315b61a5c3c78c788d2f1f3c3e687d316de106420887730efe2c7c18483aa88771f343e887d316da0dbc2cd87cf16de0efc2f48207012a1f0c32484250846070440c87db101e)) (q (ReplayFast.packedGroup 6 0x10fc51340598006107c0928039009a108c20c80590192003c821833909f20a2202ec7d1007201343e987de807304943e787cd0fa22dc402d84250c8a18fc20f84190072075402e805f030e26140938b3f0cfa2e9401a8949011a000a093c425024a017420c863f00720754887800281cb1764256405f80ba1064092863f084a00e457981d480bb1064092863f084a00e40e8804d0f9e1f343e88b7100b61f0c31b841f082244644c2820906de01740188021003e007400d820114b6017c59f85310cfa03946118c450852050409f904308f22d8c57b855906c21fec5af405f80ba0084045405d8f9a1f3c0929119130a1f445b8805b084a1924322842300be2cfc42284a7154e009c614810d129100e609287cf0f9a1f445b8805b084a1924211803922322614093805f00ba2cfc0878845129230a455341278f9e1f343e88b71024a00e488c898513fe016c21286370822008400e801b0402296c0458b3f0cfa308c6228c03022a05040ec8b5f16c631b42a581a681171924322806180ce127a02ec7cd0f9e049401c9119130a000421286490c8a108c02e805f167e129c0958027021a028a02fc7cd0f9e049488c898500ba10a43e88b7106de016c3e184250c92108c33e80e5184600d40b689490592311202ec7cf0f9a10943248645084612a45b98b3f12922214013810c80731f343e7808b15ba04943e88b7100b6109432486450846107c033805d030e12a44c28b3f0cfa2e9401c8aa7052608a4001405d80ce1f343e789ff040e1f445b8805b0f861924322803100ba0dbc2cd80610cfa19fc59f8aa7093e017c02c894900f60bbc29a826a80c32bcc03087cf0f9a1f445b8805d0b360dbc01889ff040e1f0c3b288e91166204c0ba813d024a019c6688c2301162b743248645083e106402c8bd3093e33840dd8b3f08ee11e43ec827120660ce2030c7cf0f9a1f445b8805d06de166c3e1876511c6239446a806719a2016c32486450c7e2a9c1768af300b22f4c24f8ce1167e11dc38886ad098a13bc5a5405d8062019c3e787cd13fe081c09287d116e2016c3e184250c92191420f89850306049c24f805d00c201644a48aa700f60bbc29a867f06da03d43fc858911662d8c4748ae8824f109420f81250c8a1f343e789850306022c56e87d116e2016c3e18b3f0a6219f42cb8127154e0bb41b6876511c6239446a87110d5a25bc0ad90951695049e3e687cf024e2612095c04d0fa21f3c88d40e58a6219f42cb8484811701343e887cf2265013609287cf0f9a19843318655011604cc095873315ba0394559815913fe000c3e787cd0fa22dc402d86490c8a44644c28113184619f433f8b3f154e0134254415982661f3c3e684250c7e1064049809f03a2252400181af02a7173c25c40e58f9a1f3c095873315ba198c32a808b026619843e88b710c921914211841f02a6000c010801f093e0a2c07241538f9e1f343e88b710c921914211841f052612a4072caa713060392095c6630caa022c09987cf0f9a2d7c095800281cb085c646408b8cc204943e787cd084a18fc20c831902b207545598b4b01ca022c4ff41338f9e1f343e88b7100b6108c20f910f218a001459f8985052607aa095c6550cc619843e787cd026600840958b07129104ce3e787cd0fa22dc40929119130a0dbc10486550cc2016c3248645093e2cfc44285310cfa007400d8c2319a2156423c4125824a04cc0a982a10c9e44fc23242a18f9e0a840a9c1330f9e1f3421286490846107c00080e302a600b40138021051204344a4812b0caa03220a9c1530f9e1f343e88b7100b61924322841f0822417c3308655093e2cfc442867d003e31146558aeb19820d841a28af682a704cc3e787cd0002038c3e884250c92108c011801d005604344a481530caa447455641338fa21f3c099831920b90a863e88b30826700340998002829f19540744133824a43a426b805b0f9a1f3c04b89490a6a0bbc04f89ff001a01ec08887d116e204cc255820b0f9e1f340a78a5b05422d642598b690bba18140c781bf102e240445185ba8543016c29a82ef04161f3c3e682a1016e182c0c680f116421fc4480889509fe1b8414a8ad282672614099813506de166c3999137006200cc01a8b73154e44a459f42a1841602dc30580f10fe21fdc48088d9104220740f783fb037906be3e787cd0fa22dc402d84250c9218dc211841f082204ac0a9801f003a006c145852304022a9c5ac8a5b0cfe02dc601415380b61f3c3e686490c8a108c20f8293094e2a9c5cc8b3e82571f3c3e687d116e2016c21286450846107c016802b00420a2c0c28aa718522612071c663213502ae2f48b2f02561e9202cc7d10f9e0e4402c812502b2198488e4059872202ac3e686490c7e1094211841903aa054c0d7805901ca038c085810f03e6000c3e680e3009e07a62c48162835f06bc0ac40e58fa61f3c072805882a7106431f842503aa054a0d7c6610fa21f3c39a84450005054e1c880ab0fa61f3c31b84250822019c0ac80590dae056c5ea8cd3098233b42e781a702a608020acc6490c7e418c277412b91f622cc40f40e78cd612a2064c7d30fa219ac35140ab8fa21f3c3e6863f084a108c20f84190822074c21581e90b7a0eac82c80c90c9e19e433587370e6a2b6414583130612155c231800301560a7c07382950586) (q (ReplayFast.packedGroup 6 0x128e3e987cf19e2165c680846315362a7c3588a5e8127192433786370a42104421285550b1607f43a9830d0cd2131c3ec829901ba036c25180530126216c1b6884509e61f7c2968ca690b733c42cb8463151521663c0877516a121463ef87e10fb921263e987cf0dbe1ddc27f8a57109227e2422c7d30f9a211459986df166d21163e688450b76279451f8849831e31b2422c7d30f9e1b7c3bb8b3886db1f4c3e6836c8947193c14c80dd01b6000400d913b08962212242d07f049100e63e786e9090a00e4251484391ba232a420c26315150546324863f02a1207e81d8870903310d466a47f798da01e4675468f809e192431b8423082230345fd866f05c23024293829d07462fa43fb868f2069204e3418b548fef1f4c3e684bb17fe13cc2db8b4d1585013e02787f68dc71f4c3e88b3316ca1a0c54d404f809e1a5e2f28ce6809f19a433787d10f9a20643ec84c7009e1d642c58697103e204c37147dd8fa61f443ee4813908215cc26387d90c9e1f4c3e887cf0e4633042dd8843108a204c14a86d319861c2427f87770e6a4194033854b046e00244428b32902716ec3e987d10532204c3ee48458b760a6c40987f290871f4c324863708ca1f9411f86df0b9e148454a4841995e33141a28c4c903f1a5c30587fb8e46330234bccb319fe1fec305404f8cde192431b87530d2e1f6c0f98521009d2066334841908220eac14d8819103e1c8c6608821894a204240fcc7900e22f7240cc64f05664192409c29f0dba1c2422d8cc310f201644768c7f1052098c10e48118fa21f642638a7f0fe61a0433f8afe8ff7331c1a28c508ff3237446586e88fef30343918bf28fe716ec3e987d109fe1de453f8b1d0d062bf227fc7d30fa21f3c27f47f18fbe1f8437347e58fa61f3c11f86df15421ddc54d45bb8fa21f3402d89830b761a0459e47e18cfe1a0455f4597995e165c67d47df8f9e1f345368a6b0eee29923eecacd14ce1a0c55e47db8b9e15523c1c1f303591d9632787d30f9e1b74384845b1a0a21e436884d511da12f466c886f08ed1c3e8828d068dc71c8c64e468f8c9e1f443e7904c809f109432484230046058c00180d7218a013c087460b8fa61f443058af115c619fc572460b8fa61f445398a750cfa29c22f2c723197116f654a8a970cfa2a122ddc7d10f9a260c5524597884a191420f826304ca32545d48327003600240c180688abb008c0f980dc8ab323bc4644531a1060922296cceb191209943858ba08a5315cc22d44ff96d62a843418b38898f1924322849f094e12b600d907c80731e143bf8038894b1e0c3be803889471de45a844858f9e1f345848b0f0eee2c3223cc775163111de23d843088cb1b8c370805a88c731d42db8d0688c302dc05c8a1688571f4c3e68a49148e1b7c50a43918cfa2d3a1b6cabb165a1b7c593406d8cea149a035c06d000201aa18cc207022a0dac0bb42ed825a0f3c0d742e585f6042a0bec17d02710b260d685550c3608020c2c04903090a862a48301021909ae2518643094907ae1e987ae83cf14dc87841d58a7e17b432641bb8f961c3a0d7c20f03a9056e1df87a282b3002c32b89e882671974225412b8b3e185c29c864c824f008c06a4125840e0eec04281c4819330f40b68b9c81834204123405f85a60a7202ecad50865016632f907480ab19d4828404d89ae028a023c8b30ff100e63e787cd0fa22dc402d87c3024a00e433d804d22322614104836f0b361d9447188e50fea235402a807b00b2011c4a482ef0a6a1c3c07a86db006a00cc59f8aa70d1e017c5ac90d100b9017e324863708c2149a023c7d30fa210943248423021a011c02286a880b3015403d87cf0f9a1f445b88125009a44644c2836f007219ec3e1859b0eca238c47288d50fea082402d80ad00ae252406280c715a62d6417285290dc21c3a02bc2ef0a6a03c202ac7cf0f9a1f445b88125009a44644c2836f007219ec3e1859b0eca238c47287f50412016c21286450c7e107c20c81d513fe014c4a482ef0a6a015402b80ad004e009407880f3010a021c01a803315662d2c59f8aa721fe305439c405780b61f343e7804d00a6252417787c30fa22dc40929119130a0dbc01c867b0b361d9447188e511aa14d438786db0c9218dc211841100ae016401580290a4e0b845a4405d8dc22b4a02cc05901c22f840b68be480b32ed40b68bb880af1f343e7804d00a6252402a805b0a6a1064092863f084a07544ff87d116e244644c2836f007219ec3e1859b0eca23a4459881311c6239445682090c6e10445c38b83171605d40dd813d0c5e08040f38a5a80ab016c17787c30f9e1f343e88b71024a013488c898506de00e433d859b0eca238c47288d50a6a1c3c36d87f5041210943248637084610440188021003e007400d80f30402149c1708a5b16b203045694053884a1924211810f0036042a026c00300b200c401c867b009a04943e787cd0fa22dc402d87d30f86109431f8419000a410c0ea89ff040e014c59f86a90a62165c02a8051130a25241b782ef0eca238c47287f511aa03d489c80850d5a25bc55940538f9e1f3420c81250c7e109400281d513fe081c0048031007219ec3e88b7100b61f0c211805700a626144a4836f0b360bbc29a876511c623943fa88d501ea44e404286ad05862aca02cc05d0c92191400180590942) (ReplayFast.packedGroup 6 0x13c34b87d10c1600e43e6804f0eae0cec6708093061e0c4c14d829d053e08bc162852c8127182c0278637059233843b9823d0c7e108c20f83a30baa154c1b6823f0125013e11e80391762182c3e887cd00721d542b9875706760b2411e804f07460a7418782c50456128c1248ccb107a229c440845908ea12943f9868114fd013e30587d10f9a00e43aa86370ae60b2432485210ee608f431f85d50aa60db434180591996013c2798bff0fb216ec36e86e8809f18fc31b85d50fa233c42318c090fb210bc371867f009d1a0e11e845b1102229c41e87f701160974115824706760c32305c0390ca110b623f80c0859300e481b87cd0fa61bfc16d86490dfa18dc291842d007210942088bb10b9e0e8c188835b059114b664282630492421c10d44c78caa1942251c0390fa21f343ab875508a70cec2b98530885b1f3401c87d30dfa1bfc16d82c509e240dc3e887570eaa0cec2b9842d17de01d462c442d8a622fec03a8c64872311ec43c9053085908ae211841f04560a2a1b6c6490c8a10f424f423fa0b20a2a030c6490c8a10e424f40398cee19a401c80ad0822108c33782e10532018432787d10f9e107c14582230e6d018633b806082f333943848ce280c300e405684110846018433782e081171f4c251808b0d0619fc593408b8fa61f445aa86811651018633a8039015a192431b8061011619bc3348527072214b4655408b80c20a7401c80ad0c9218dc04591170cde149c2dc80590a5a19a401c807719d5022e030829d074619bc33486370c9200e40568527084a43f43e887cd0116114c67d84c718da10ac0ec81791889018601c86490c8a08fc337866900c20db211fc669047e19bc01c82c722161c3a11fc29d0c9e1f443e79041047d16f61328246847f109401c80ad053a0e8c87e82c70fa61f443e6866f18ea33ec3ac858b189a0764045860b047e2834505867d140916e62e784ba8a5b1f4c3e88a63158e19fc56244c799c213ec67d40c98fe616ec36e80c888a71f44229436d815a104421182e10c6e192429387d30fa232bc655839106da16ec25186df1025128e3e987d10b7903263f987d10f9e03243bc8a7b0cfe2c2a217c7d1085d0e4665184fb195d01661c8805919c9114e3ee87e114d219f4530442f8dc62a7433e8a8a872313dc27d8cdc82a31f3c3e6909080b313d467840398cee00e2029c08f058500e633a8038809f1a0459a40398f9e1f3401c87910f1e0ea43eb8c590b9a01e465340398f9e192431b804f0d1e19bc334805307460a743ec84c7007233946738ce10b7620443f987790dba032429080d300b206b201cc04f0d1e014c1d183110ea60cec14e82c50cd2131c14d866f0c9e00e46598cff049220f4453888d0fb6155467a85b1222a12c424284bd08f644042518cd88073013c347805307460c443a9833b053a0b1433484c70cde114c0a88cab049220f441f88a710be223446787db053a0b1414d864f0c9218dc2908ccb19d600e42d884b1097a44042518cf9097e33420a8c3a306221d4c21740c995321a045954053809e1a3c334866f0c9e1f443e787d9098e014c6728ce71946338404980c900b2413481a4059898e1f6467085bb1946193c3e987cf10221fcc3bc86dd0e12338c3688059096632141318a98819319a4670866f19ca131c32787d30f9e1094322841f0aaa154c25d84b90ea6162c188830d0a5a0e4414a80d10da6000c0988ce3088a05440c18c1f0e120014064888512f50e463e88850812716ec6328ce719ca1f44324863f0c6e17542908cdd0b6e1b8c36e83911649014e347804f0cd2131c3ec866f0c9e1f443e787c3012632cc67f8d070b76014c2b987530c160f8c3f284ab0eca13fc2dc904d0dc51fc6421887c8b73176c30185b90f6a229445989048fcb31e403c8cf480a719bc683866919fe1f443e684250c7e18dc20887590aaa154419d835b0baa155c0fe80531a0a1c2481a829b053a0a7c1628249107e217c46388cf0d721b9c2cbc4bd09e212da029c66919fe193c3e987cf0846107c20c84110da601648398053053e326466c830f04c611ec1898ac08127013c347864f0fa21f3c049904d0b2d014e32787d30f9e1b4436982bb09660a5402945978cd21f443e68759067610bc65587e5058a092441b88ef105640d414d830f053e0c4c2cb405381ba014c06d47e5a06a0a72217c669085d1ba63ba84fe8947193c540844a88a71a3c02786690cde33ec217d0351041024e33484c70fb219bc32787d30f9e15542a985730ea6162c2ab8311061a0c4c04984bb097213c425e84a3058a0a5406886d3000611140a88005110a114c43c887d11da237443788cb103210bc66890ed19a5128e25c84bd097613c42088637084a07f433487d108320a6486c84a30dd232ac22d887d11ba232c3f887df8b761b7c42486e28dd3106425c829921b212ec27887d10f9e116c43c887d11da237441488cb0fca1f7c37486e70fc231b44228775159521163bb89b9031e28623f2c29f0a5a165e82c8221191914b62dd87e50c15128e14f86690cde33ec2dd845b10f223b443788bf094634043ba86ba8947193c8398818812715543a9830d0622162c2b98669098e1f64337864f0fa61f3c32486370a42024c16282950da6128c2968ccb0b761b74371877709fd14b63e7845b10fa237446588590dd1))))) (q (q (q (ReplayFast.packedGroup 6 0x1504390484f898612fc6f0484b898612fc6e9484985fa107a414c66d1051211672c847d1a3120fe23f8456906f11f46a2482984e6095a413c48100a120861418819865e211a409c54305c920362c4843b08e214e440648118aae154a406c4710aaa1234401480b88ea11622b4c5690aa52026330904e900717042e3864c900341ac3f747ff8ad615423fdd08f08b11fde38486848fe7069c10781cb0c991fbe130821c8fdb14dc22546978d2e0bb23f4c6570ca11f9623f84588fc3097412c47df890235023eec1f3024d1f66197826f108d1f5e2a1810c86670ccc11d47d38bfa0f4c0d747d1983a1c623e7c4e5089d1f36189873a8f8711f422c47c18a760bfc39047b784d208723dac7070e011ece439852d0d751ebe338909c8f4b1e6438386b68f47199400b844e874f0e9c18747a1838e06aa3cfc31304411e76371820791ae1192055c20701551d963e3912486ff081c85443198b2a0c620c2c37f030905f6003817c82b71f1c0ad47638f921d8a0e1c207038506f610381bc837f081c0df41c5840e07123b0c7c50f691c7e3e287b684171f143d940ef841603ba38ec7c90ec11c6e3e3879e81eb082c07a40f1841603c2388c7cb0e2105de104817682e708240b94175841205d238cc7c70f411c3e3e387a48e1b1f1c3ce46e98f8e1e8a371c7cb0e191b46436884e8d6b22cc44346979166209a347c85f10191a0e42f88028d03217c3f74649914e202a322c8a7100118fe45387ec8c6f2364448462f91b2212a305c8e5113d179647288988b7723d4447458f919a1ffa296c8dd118513fe47788b889f323bc3f444a591da22da251c8b50c5d1196457862e88c722b43174443915618ba203c8a90c5d0bb64348406840b219c20341ed840a07b20f7c20503dd03ce10580f283e308140f8409981320bb20f3c61103cd07ae3e781ea85cb084c172404d80220132220c0170b1d038e00980e280af082c02b443d8f9644e221dc02b220d10be1bc90fe8857003c84f4425802642f2087c213021d0436109810c83a3083c0e8410b8426042a0e7c20f039d074e10781d28403083410041fd841a07f2211c7d30e3d107e3e9871c88331f4c38d44118fa61c620c3c211030d06061088180830708440c141fb841a07ea0ffc20d03fd0b263e687c085431f3c3d7423f84260a82118c3cf21b1086e203862f21c621aa0e0c861080d05e6203886d10d50546338851d00c3009c239405981ee0292028c4bf0861013e81f882a8073013c01c84c6809f0b2401c87d30fa21f3c3e684250c9218dc208804f00c2328c67081510f1e19442e885cd18ca14843aa858b187a01441008bfb00b20764523865b02f105460308ce7009e328c27c85e4819300540014051807210943248423083e0b4c012825701b2000c0288293001e043a030c7d10f9a00e43aa858b0ae61d5c19d82c90f9e10943248637082201840a881c10f1e2ec41c383a90b9a152c0fe85210116418410d845b10f623bc429843b060e0c4c39c408b85a6009406e4061885601843fd8cfe80c318dc32482c9085600e45d882310a4e10bc32887d10f9a1d5c20c8411087a16e425b83ab00c20a7412580c9047e022a21ec43d181a01dc67a443d8e4610ee5f98077197908c601c86510846107c16980250532095c1138231052510be21582c90e1d10ae3e887cd00721d542c5804f0592109432486370846104427c8caf196630d4217852705c22fbc10084fb0856076462c83a3053910be01c804f059232bc65586510fb210bc2dd877509fe196c35a442f8c92191424f84a70882411a1b6c4bb0346037211fc4fb181908c60018005087508be15d829a843701642798bfe80cf453422c405b85a6009412d404f8f9e1f34027805b2212339a02dc04f0c1608f416480390fa21f34211841f083210443ab8755067615cc8858d0719fe110c477882b1762016c187829b062608bc14f8c9904c6086a02dc05b0fa21f3401c87550eae08f45d887cf0612019c25184f106da12ea033c04f0c16442c3e887cd00721d543ab833b0ae60b24683858b18a208f467f86490c8a108c20f841908220b1423282c70532116c606887f11021f6446688a7101220f40a5824702d6098c1328c99175a1994118801b093e01a202dc039047a182c027910b0592341c5d88cff0c92191431f86370a4233d488a84a3058a0b1c60687d9053a022c1d1849f087a17542a9404f8c16013c11e82c90846107c208805b05161f6411382e10531016e67086490c8a196c0338179093e1ba402d404f847a00e45d8804f0c1608f416480390fa21f34211841908221d5c3aa833b0ae608fc187829b053a08bc16282e109460924278883d096e229c36688810586116404e84d7208e221211fc60b0fa21f3401c87550eae013c3e78309047e0db4217444390f620dc22d8465049110be3e887cd00721d542b984bb0972154c27884bd0886155c22d8cd1072321e4476886f086908fe3e8860b00721f343ab830907461d543e7823f07220db420887d100721f343ab835b0c6e10940fe804f047a0b243248419097612e4278852709461f6416287df21b20a621c8c6490c8a198424f423f8fa2182c01c87cd0eae0c243aa8573009e0b243e7823f06db152c39c423f897612e42a984f1097a110c2ab845b07223352115c47b0127453c22b404f8ee6) (ReplayFast.packedGroup 6 0x5b408a8c5f18722a1c0d3854b02c52d6e109820f00fe02044884b59890211ec5cd4b5786f20dc412c4b55801e0b0411d4b4f834a17c40d74b4d87820c425a5c65310bd2d261b7859b02ea449c0794b3f86e60bcc1258290967b0dbc38e4b3b803a05a20afc15f062207e60fc83ed03fe161459d415f87e6057c0ff8b3b8c2a155215fc5a50b3a11c215ec2bd057e109a59cc83311752cde28884b694cb19e40168a6508e6167c2544b358a2e12da599c4b90a7a2cc63088526965f09641f8837100712cb6332823896570acc14d4b29895211c2587cb0f164f2c9c27b84fb1fd12c9e7fb84f51fdd2c962f782a08f8319cc3e04b1f85360a7415882ab163b0b442134b0f9cc6396c2798e5c960f0acc5834b0d856a197c36a4b0b8ab22302583c299053627dc5744af98bf22be2580c2b3056a13ba57fc63109dd2bf61fc83ef053916ae2d585a708812a661f88a9895f3284415083c705352bde37e870505ee1c82237c4b7097611bc2398ab18c1e2ac257ac7090d712ba600782b311962b64574823a95e30b1414c4ae987822ba2577c3a903552bae14d829907d62ba6179842695cb21c42194ae384760de411b4add80120a0411b4adb890210c256cc2b3001e232c1bc823a94cb00b453240e181c200fa567c00904e22b3a56ac0250ce60b7c12d4ad3959600fa568cfeb08fa3f8a567c237079208e2566c02d08e5187630e82c895971a0443b4ac788fa10c2562c16d00812b0e533868695831a7c1494abf8c22185e30b8554954f0b4c0128673154e017a55ec5cd0aa92aee14e83c305312ade13e8894956719cc3824ab18b3e0752556c39905352aa615d822f014e02941e281a1001a0742553c257154b0a641f48aa386e62a7a550c29d153e0a620afc3f302be298630d82008c430b54339862114c20fb410082990052096c12b834f153d188630f86210e092a7e17c83c3084d2a7633686a69537094c54cc3e905392a5e0128a7694ff084c108801f14fd2a565e18917176d29fe0048a7e922f08341088916952708341078a818746069253fc27100c529ee109820d14ef0b4c06a4a758cea10ea539ca7317e2083c03b8cbb00ea316c1068a7694e7084c106820f14ea29cc2158bc700e201cc62d8cbb14ef173c0d34a75852a084c106820f14ee29d42158bc700e201cc62d8cbb0b9e06a253bc2d319360a5416284bd14ee32ec53d8bc700e2054c62d4a7b853e084c10782b3014631f40028a7a94ef08341078a7694e70a7c109820d01b613c45394a75853e31f4109820d14ea13c404580db01ae326c162801b14f72e54400c261048a200441a4a75853e31f4109821114e60b141698295193629d4415903f20760914461825d04c232fc5ca806b08ea124422b8cb694eb0a7c109820d041e29d465b802701ae144465d8a7780f2069462d4a759936084c108821d04ba098c1308cbf172a01ac23a849908ae32d443c9053086129ce63e841d0426083421080d5024e009c00d8025186e32dc5ca8289193629b6130895510561fba4aac20d042240fc81d845b048e050c0a2895494d714ec37982f7084529a623d868508ae299e84788ba94cb19e42374a638c9e1b6436985410845298616a829c94bf053422d868f1105296e2ce8a598c2e193252bc66f0f721d523e0c6ff0e0a1f0412b4a49800240fc27c903b08b20104123857302d60cec0b34a4787da18540d181fc80a70bec02943cf879e074251fc2f5053128de33384c6944f162c2a84a19a1ba0a9a1b4c3690e39285614e829907860bec1614a1187a21b3c1504a0f8b5e0e0c0c34a0d84ca1a1c45c824694170c9418549ff8d821a4439049fd956e05ca4fdc5cd097127e616a88ac93ef0a641f5829a93d317b42f9855293cf02a405182fb0219216613d835104b100e601c8858901b00e440647f380721fca401c0391005075601c81d4825700e4095448980721222326c0390c99109e01c842693cb108c20882f713b70abc14c49d980720a6412b825b055e0dcc21349bb924e294a4dcc18f13b1234646884329363279c520818d160526b62e881a6930b26245088195141d260e1d4829a9303312440e496f8376235c4734949802e08da4a3c47508ad250e4198432924f2c640c689f4922f0d5c0b04059800a0162482d0571061240645888e90e3923d60e380a891e700340e3813a91df14b435c48ed874606b21c8c39108b5239613080c091c7007c00148e1945a28840a1895691bb1ddc51b48db95f21b7458048d989ae12da36fca8d15221b7c53048cf89de12e2466c57308b1232e159800f046d1f463e88442919323fc3b048bf801222fa461c263048922fe138823680ab0aec275403980aa00e245cd085117922de19d8313061922d689784309167098c12348af858e0912456c2bb053122ae32d8650845b08b418748a98042000a453c3a90539229622b88a38d02220a44fc2711129226623d8ae6912f137425b4895803e095a449c47b112310c48a68456911f197c328488d91f61c3a0e7c1cf03a60f2c09c4887878a074a442c5eb0ba9220614e84b701a621b243dc327061d112e00b844a90df0bdc20f486d87ee07fa435c5a50b3a11aa434cbf517ee1932433c5d10aa5219630e852090c73114621842690c3155c2a8485f8cce194242ec5d10aa9216e29d872090b30f24178842690a3)) (q (ReplayFast.packedGroup 6 0x25fc18881ef0c1a1d444be4347886621dc341811f06260c5c1878c5a848308441078951083a083420b816302c2152c4bb811916ba25aa0b7c229000a2a54000820d042205bc5cb816d006630e40b181610676214c2b98b9702da30e464f80c10b1233220b7c0010452003c0068005041a084442b803302de0454089843310e240ec1208b8d02c20cec3fa834704922e4a120c2290002003c006800502de044c42b803304822e4c1a3c213041a249420e820d041e105c48b424182de0004114800f001a00141208113022a10cc43b907904420eec438903b10ae0bac019836b083a083410784170fea0d1c48bc0af00ea28745c78a8106710d1e5ba820301de011c176834704911fd6109820d058a02c406a8b84848719a45b2416f800208a4007800d000a215c175803306d60904106820f1326245c1218943171a24c40a0816f1726277c131874b015e278c077876321be1fd24a1c917041a083c10881630ae6250c18489bf022e10cc4388589207e11645cd4943841a083c4c981a51396065c5c74243883a083c20b8243172924c6107820d1326084c057892594ee2e1248bc20f041a264c1088161138a04fc5c6485784821074106820f084208445b6899313520a24149866d10ae092c0b089c5027e02bc02d8be290af083c106899304821074109841701aa26cc05a8b8502da2f8c48b8bf104870ce418b89be84831074109820d041e10841088b9102da00cc61781610482264c4d482890496035412189b2848308441068b9102da30bc0b08033083a084c2108113048229bc50e82890496035455a8243816a2faa120c211041a058420e820f082e108419c891706120a240d28a79140a0634629422984260834120891b041e264c121822914462dbc5b88a050496284c00080d501622eba429c211041a2492120c20d041e09041c381a5032e2eea120c85316de2a545e48213041e0904488893104520454089892d12560c245e38b731286215a120c85316de2a545e4841d082e10842078b6716e22da45e1824316c22d7c19d8b810482002441a8b7d1781214e5d9800717022d7c1218b6b16d2214a492c35f02c1214e5d9800717022d7c11482430026084c4968931124a24ac4298309178d214e2078421083a105c5e0830710a613e401f825d170524960038b8116be090c54a8bc9002600041078211062604dc2ab892515a610ca492c40f0842107420b8bc1042609741348bd10cda095c10b829512492e0e1348bd10cda2d9632a8b6496fb414c8358433022e087a5b9c113060d2dc6109821104ba00cc0358b8096df084c106820f042224244a8895916d2090a5b5c20d041e0e1c0c681a5177508a61218001067608a412e8ae58cee0962114c0010422083419d8161176e2d8c1218a9517922dac138801304522e045d9816d008225ac27c811915c92dae108820d04862a545e4841d0426105c210840f17822dac5c0800717662db4484895916d302bc5b48bae96db045408988d096d7108420e80010422083419d8161176e2d8c018814f05252da60008a7a96c708341088a05027e258a121ca951792000420e8213041a105c210840f04222f0c121806b17022d8c5d98013178209844908a0512c62d9c5b48241067604fc0b08bb696d3083c108883d106a20cc8358433043e155c189813696cf0004109820d16cd2d8e1098211048601ac5c08bc3152a044400c8b6312c609945e886590cd22d963b386a696c7090c109821100d62e04000820d02da2edc2c5816294e3084c1088a7112da00cc49642439786000420e820d084208445b18bb304860cec0b08bb7068a2f1c1868229029e0a2a121c25d0002084c106821116ca24244ac824316cf0b1405a80d5175d090e54a8bc9083a105c210840f16ce2e040048bc1048620f441a883320d610cc08c821e96cf0104886824096cb097454a8bc90002107410684170842103c1088115022623445e08009170205b45db81630ae616240608bcc96c710742108013000e0a225afc031152a2f2420e8213041e1084108891112a200cc4d48b5f058a2d8419d824b05122f0c009822904822ecc4df883d022e250a5b0c211041e25441068993000205844e2813f176d2d7e107820d1326084c488800101aa2d7a54ac001083a084c106820f0842084400b800b002200545d98b81152a24444c9895102da00cc5db89a902c20a24125812716bf2d8c4d94a95801600445c0840f0842107420b801717822d7c12e8261152a2f0a5afc00b00222e0400a8bb3002e000420e8213041a105c210821116be05b40898bb702c22d8419c892b143a29bc144824b024e2ad45b1c0b5175d2d860008011176e002c2148917150d2d7e0058011002e000420e8213041a1084108890912c6256414480af14ee2eba54ac011081e108420e8417002e2f0400a823d00022d7c1348bd10cda096454a83591766103c210841d082e2f041088339178e0c5c4b54a959766000420e8213082e05b40898033152a0ce44954b5f9766107420b821112c605b40898a95067229ba543c001083a083410784170842103c1088a87002e004400a8bc105122ecc5c08bc304c226a45028963031605b40898bbb176e29bc0d2816116bb0c2419c4a8780021074106820f082e1084207821121ee327c5cb800f001a32041448c1b04c226a450289630316) (q (ReplayFast.packedGroup 6 0x1084108842b037a0014031806509220a2a0dec213041e10ac6438c3f194a18e420e84170c8210841088b9f051206f413085d5227e2a4c6108339197605b418b895e83d3083410881e884531074109842104220014031806521ea0a2a0decc3f0426083c2158c87194a0b1420e8421081e08445cf828904c2091441a906b037a0a541d280a106c232ec0068345184205b44b041bd8426083c215829b053e06f20e1c4bd0426083c2d88001004a006c0138023038608a414d829d053e0b1416d824118d232945cf8071179e10ac4008c8684831074109820f084201cc03c8c2d1776315c5c78c6318e610ac279828918a612c41308955111508a620e8213041a083c21081bf00e601e46168bbb18ae2e3c63180a108560a541448c5301b609842788955111612c20dfc213041a083c6348071179e0284215829f052a036c27881be842f1d9c39b41ef8752084c1078295014207920e1c20f041a06940e18a930752079403981ed99e61c8c65d41e597b61c8c5e341bf883a10841448ca5173e336c61f8c87037e06f20e1c025004e083c10681a50002006c10980a1053e008c25e85b1152610ac53983a9052a036c27881c319b6320c6508b9b0fde241425841c3883a108414481c30e4632c20e1c723189e325c5368baa837f09844aa882a837b32945cf87ef190d05c6109820d041e035406d80010966028a0b7cb97116a2e4205ac41d08420a4c00f828a8163084c106820f0422000454a8229001e001405889111212246c05a8115022624dc495872d0e621ccc49e893f06de166c1df85e902de152c0d3893b031e070c62f8b8f18a6206c5b690df04d21d8a0b7c213041a246c1088909041e244420e84170842103c0b18939028230bc5c68c3916da0974134826110c62a7461940b584260834058891b0422242410789110452003400080b502e2152c0b78937181e178c2ca8161037a06fc0f281ed0c1a1d444a041e58426083448d820f031624420e2c24d04a106fe4118825214e09340e2840102e506f61fd83fd13fa07120b8c213041a246c1078911034e24ec0c78c1082df083c10980b1122208a40068001016a152c49b85e3041a246c1088909027e24b40c581bf102e25fc0b78751128218341f381ee82df083c1068229001a084c058891b1222062c60881a5000a2e2420b841d001e10842078c13000205bc1338211121205c4320807703ca30841bf83a9068e0a8449f416f8426083448d8211121204fc496841d08422484144824b01aa24a405d8bde816b084c106891b042224240b189390282303a058c229000a00340078a950002107420b8421081e05bc5c48c1b1826090401980b5042e18ac2ee85e311a201741db82e7016202bc0c580f1130206f2058cb8900661074210820d140a02c451e4217800208a4007800d000a05bc12080b5041a083c2f28217034e28f40c98c108bcb0004114800f001a00140b78241016a08341078217034e062c60840b5971200cc20e820d041e1084108899313520a2405a824b02c2271409f8c0e816b083c10689930426035405a89b2842f08a4006800502de2e241208033083a003c2108a95000208342f28a0501630a24109820d0162085c53b8bde842f084c106820f00ea01dc0598c11184228e410b81a48163084c10680d5142602c45ef45e59836105c20e8421081e304c109820d041e192c32080af03162f7c60881bf01ae03540d2881d0c5e1794573829f07760b9c05384b309d21ab415345e58426083c25e8295014d0906106820f042225444ac818b048102d605a8bde868f084c320830989ba2aa2120c211041e254420b8229001a10740078421081e05bc609800517122a5400083090bc60902184c211041a256460d841d082e1084207843310e213e402080af04c22f7c53d8c16848305bc108820f12a206fc40e8c491036179440b897f041a25642ad86250c5a09040f783ff01e109061068211015e256210bc2950966029a0b7c229000a2a5400086470c72084c106864b0c8208440b78959015e085c5438a7710d1085e108820d02de256410789510452062c057800d001e000420e8417042e314c5f581a7034a09041a3830912ed0d1e617820d041e069c1088959083a103c2a58979028a25b453d8a9306c1085e108820d02de256410789510452062c002800d001e085c5c781a5068e10cc43b8683023e0c5c5498b94868f08441078951083a105c184c11912d60e8c19c4217842208340b78959041e2544114818b015e0034007841d082e0d1c0d282170bc604644b58339061225b41f087f507760b9c0e18817103a25fc62481ef0c4e03c23fac21102de25ac114800d083a105c007833906120004110882b09f2010412e826904c22b941218ca8842f10cc438887709f21a0c020811f05d60edc10b8969013a25d42f3852f038626040784347842208340b78959041e25440c580af0002084c5f383470fea10cc43884f90082098453b8c568feb0004109820d042205bc4ac820f12a208a40c580af17ce035406b800d001e107420b85570bc604644b583390aa60c244b683e10fea070c1dd829512d11fd6108820d12b2103c40b881d12fe31240f780570c1a25ec4be86f30f1a18721a3c211041a2564107895104520034007841d082e25c41ed83b1068e155c2f18119038625ac40b83390aa2) (ReplayFast.packedGroup 6 0xbbc576495d91d61c724aac9f3031a29424a3c18d0bd2294a4a1c20d041e08444ad818d12a525063e4836f0b362d1a34bc64b08421a6c3904479841a083c0908641082e1dcc150893f127a11e20f8c13f06c61a5c0f8493f841a083c3c28779137524f6106820f0eee24ee4dc8a34926f084c107841708420b0c00880a2926b31a45dd84c318dd24c63958650925b0afc3264119823210d2495c2f1058524a62f881d0879f17c41e74395872a0c3a492c3930535248e4848b2882530dec094891f8b52061a48bc5930e39043e17d810e89ab135425c491185b60a72484c4710a7211ca482c3c90671236e25c85370975222e3d3879490f717b4276486989fe20aa376c6ed0a76108a42bc3a310f5214e16b82cd084d1f3e00887ce905f1cd41be873c904b0c3c1b8831081cf18cc31a847301ce11b2411c3e904762a8c423481d8a6e27a42aa8a5b0aa5206e2af90ca902f001c83b48018b1e20ba3f4c6690fd11cc601380d68dbf084c1068a968d4b1a94037807517751a965d7807117cd12ce32d90b2868f0ca4423426780d60194004828a83df190432586390c8e21a403d800509522e140f2c481016106fe33982d50e0106f6109820d211905be0b781bd0c8e084c106864b029e0d1c0f7806f03ca07a454b81ed0d4a129c0df87310dbe12cc13347f592c60504502426788421074148864b084618e420785cd0b9e0b246358c5718e62e3c13282668e63173c635847f171d1b7e109820f16b624d403e89dc8d4b084c10681bd029e0d1c0b781ef00de079454b81e9083a108400d86258dba1c2c145434782de06f431c841d042608343258421081e084403a8071175e07a454b85cd179a2f0c0f68bd70592108c1a384f10c4a035416286a50dba09741458245001220f4032908f128d1b7632382130c960844031806b0016127a352c07117862f345e88647083a0834107864b08422e0414884a704ca11fc4d4818b140918965e18bcd17a2191c20e864b0842006c0688b810522129c132847f0dbd0d1e5e18bcd17a2191c20e8213041a192c21080d700362e0414884a704ca11fc133ca91150a1b7454641ed8426083416d851701b507a6109820d004e144406b41e58b9e2f9a0b7c1bd0426083c026842b02de0014001814f016b008432382130c96084424f80b500d505be0f681e502de06f4109820f085617340f4807517d62e14133850f096e12f42c386710426083c889846b000200b423a80a117da0a7c12042678c72103c164867504cd07a60de85cf03da07940b78213041e10ac20e8421081e08445f38c53171e0d1c1448c5704c21894259850f01460b846398001001a0b1c0f48c1112ba05b4616462598ae1074109820f085610841448b8f18a612dc25e86250ce21a9414f80a10002161c23946a58ce2090423a862b8b0e11aa312cc5704c22f9c1098421081e08441708c7305320b1c14f895d123e00d41204347837a17340f68213041e0794026864b0cf20d1c25984c714c90d1e33c8639081e12dc28782c904cf161c32885510e521d520f6c16f037a084c107804d0c8e18e4325864110d201d42e78c5e83cb05bc0f28647037a084c107804d0c9612841a3842b00f607b403a8beb180a2e1423e80b10146028425e829f08620904573887317da0974134852d04ce30020f6c5cf0c8e084c107804d0c96128403d8c5318de07b45c780b10146028425e829f08620904573887318ae0974134852d18d6099e35c866d0e0e195435241e5837a2fe403a81bf8b9e318a0b7c1bd068e084c107842b009a08340b881bf058a0b4c16d829f052a173431584bd0966027406b9047004e18b40b78ca10c4a2e6a0b7c6470c96128414f8731175605bc5ac826682df0a7c0b78313061e0792398c47d0e6231ec5738269029e32a2398c47d0c72103c1648241191e324c64b843110e614b435c86bb0efa236a315c213041e013403d86470c96028c59b8005094202c4315862d972e32044008c9e8c572d64133847d194218964008c828bcb421c10e4267829e2e8a120c26115cd07be2e78bba83db173c0e1cc6308fa2e3a0dfc213041a083c05080a7000212cc06b41bd837a083410781bf17fa01d40f641bf841a083c03c807717ce26b46058a930e462fc20dec213041a083c0e181bd05b6035414c8001014606fc03980791776229c54981e517b506fe14c8213041a0354013801b004a000414e8127037e229c5498cf303cb1c8c53941bd838618e4109820d041e192c0de852101b6035c00080a304820834107807300f22eec0d28a9303dd06f60e18213041a083c01380d514f606f4039807904ce2eec4d68a9303c9099e20e8213041a083c3208421042210ac05380a315520a7c14a8005002206945c7828918be315c6298c6f04c212fc4918965006a2b9a125c47d0161070e109820d0386035c27880d5058a12f431c864b0b6229ec16d8521037a092c0f48213041e01e41068a7b01ae13c425e85b10962222c81d826718ae26b45498cb10e46326a133c213041a03541628249048a084c107842b0c72192c320800318ba0014274822f0bca0d141338a93074a17522f2cb8d04c230ba133cb9504c231f2125c07900e62f0c5dd81e9176e12c4549888b178e40ec1a28248837b083410781bd04832f3c03881ed98d226b454981ec837b07a420e8213041e)))) (q (q (ReplayFast.packedGroup 6 0x13a410784ed0022084c050829f041a06a40318c6f0856314c0f080d10d761df43bd877503822c6a068c8c720f21e7c1874065841a083c0d48063097612e41428c6f18e612f414d829f053a0b1427886390c96019462b82d30a4e19e4328865518d61c248768b0b0d710196639864b0842107c25e829d058a13c414d8c6f042619042078211047a0b840f480d118c60bac32882291602005c18d847500ca2e3c23f830a8637115c43e884321da0c2e3348c6a845308f414f8213041e105c2108c53058601341148c5f171e070c12042eb98c608f4323841d0c96108433186610caa314c1458c5f093e41a46354285897212f414d829f053a12ec106820f0352018c37c850f05aa318c62b86510cc6198432a8c5318be31ac0f1c263113107866348c6f0426083c25e8935097e029c215893718bd077e0ef877f0ef229520efc8dd145d06760b2899b131e050c6258c470e12310a076c20f041a08444a585910b36266c3a189a080c703b40ce806283bb1c8433d876283b7192c21086ef083d03b6031820d041e03b40c9899081db0664031c0630c9610840768b1503b3107c51b872081db0844031897301da2c5c2cd836f05d6083c4e9821312660834517841d04061084177853512ba249c0ec8057076e0eec0d981b715ae2aac89b872f006200cc53e8223085e0a4c336865083b308444b982131266083451781df03b60f941f08b4915722b7c0a7803100662cfc53e405783ba14d4177821b05da06d40dc80472142015c0ec817283bb0bbc0f181e103ba0bb402390a112c103b61758063042225cc10782131266083451780ed06360a141b5836306ce29f456f8ad70d2e1d1458a81210a6a18341088973041e274c1068a2f04061cb43938b11124e178c2ca87d085d7018c106820f0c9610843e587c5162a048420f87210dd6131a142c06307120c6c142821112e6083c4e982131266083451780ed04060bb487790a1183a0c2c53e803306320bac588430b80c60e2418d8285042624cc0768697061614d458a4389841a28bc10783e707c204843a28ade8637083c03189d3041a28bc1db83bf15ae1c9c493430b842225cc10789d3041a28bc10182ed21de428460e82eb1622178c2ca8115043607740b9420ba142011c2cc820a85d71c9449385e90e310a16109893305d60bbc53e86971629094610683670e5a287a127c20d11fa1c9412741c5841a083c1eb83dd144a1d14090419186d60bac01982ed038a011c0c8424f8e32294a105c0350a6605dc0c8c1b101e9018e0c88943083a084c1068203041e1084108899d122a0f6c03189f504161c9c39289c1026e27b41d68367022e16545bc81c513561a5c4f882ef04a209348618177063600c401a8215158227820e2c03305d607140bb420b882e083c03189f5041a26741ed8213122a250c325842113e60dbc2cd814f0e4227c4177853504160ebc1d68389135e27043978651049e26ac019867f0ec632fc473832918920b0c03d80f4849f107421082230516093c14e420b841e084c48a82ef0b360dbc3e4820302f223ac59e4063841a083c4ce83db12860ecc03189f306de166c3e3820f04262454076820d0406192c142867b0ec6237c47588ff02f20b9c17182ef135e26dc4f888490de21b6c1058120850b1f1c1078213122a080c32584210e42257c4f841c186221d442aa406387661f1c3cc820d041e26741ed8213122a250c07682030c9610840e087930242340c031872119fa27c438482ef0416240c4838c1d02f21c641b385e113821cb44f6406381da340c1078213122a08344ce830b13e21abc35889b1135e018c5d580350066278434f89aa80c7084c325864104220e2c142869f0932424c03142858426105c210821100d6019414286aa8717006c00e8c0b03b2313a185c20f0426245410886970d3226ac0358033175507063cc820d041e26744a180ed04221d143a189c702ca04fc3ca8c4e81db18e4106820f081e08443b98479059219bc1c587450e86059407681c1071e250c203818d13de271c0a2830a880f08341088165144a29340a1830b986e24c418541c1841a084432084170ee60a841098203041e192c2108a2f12662c644e9897316262b7c3e385e9077e1644304836307c21d9c3908b1505de14d410d40ed8ee618e420782c90c82105c150820d040608442d985b51202253c49d87c701da063c4b288e1145a1644231860b0ae903b63e3820d042205941098203041e264448789c313a204fc1b183e10b2215d462388a1113a1e6c40a81c1080e03b40ba4901841a083c4b8438b88f2190420b877305420834107838b120225c60cd81950efe268a480c7730c72103c1648213041e25a44808965031e243c29a852b13aa1bbc4e64901929e166c1b78641082e1dcc150893b0f8e16d42d98203120125ae109820d12320bbc5184969841a083c519818f13ad24ee106820f12752596109820d123214d42958a310dde28a24a7c20d041e08444a7818f12ad0e2e3b98641082e0a84109820d0406192c2108211029e1c844b2838b145e24cc58c8973162e2c543e3895d877e0dbc2cd82ef12ba0d0440a817903be076c4b0c057036205ca1c5c213041a080c1c5838d128606345288a53123a258452749658426080c107821113a627d44f9891512a627c41c5838d12c31f1c1b7859b12bf) (ReplayFast.packedGroup 6 0xec401b86ad03220f9407a81b3930a1b2c3a7865081eb14d404282a7109a437402388d301ea1c4401880330cf62cfc50441918c96108435e86f101d2108a092c213041a06a402b818d123a00dc10787cb0f8e0f9452986c30d8a2904053808716ed02de109820d0352015c0c6891d006e18e4107840f05ce0b8c1778985142e0f9436280b7022b1bc4078c795059102de109820d0352015c0c6891d05de0f9401b820f05ce26143638a41010e1b141c5879303be08bc5ed40ab841a06a402b818d0762250c101820f015618a42c885950b362934525831b0e8609440908179049e1c9449f40ab841a06a402b818d128600dc356820f01560d8c1b78367144a0c6c50f874502421c9c1c58947127e056c47888ff0ec2181c3a58a4c8157084c10681a900ae063448e83b1128600dc35686470406083c325820502f243bc176862f0c6e235c47e90a72142082c51e80ab032202dc078821b128e179c0da85e3136205dc52586c3006210dc1f284a90cf604ba078c1a900ae06341068a09147a084c48e83b1006e1ab432584210c4603c437183e50d3a108c08a838b0dd2077c37786f108c2291208ac213041a06a402b818d123a0ec44a180370d5a083c36286c3130a290404282a9024a2db426540f18c4602b410681a900ae0634109891d006e1ab431c820f0c96103c36d84fd148a149429384ab08ba117c526860702420b243ca86c91482021c26440b78406015c1d890ef015605e447e820511ae3124109820d0352063448e80370d5a18e4107840f037203c43118085010e26144d886cf0d8e0e2c1f286e903861dcc0ef86db059102ae109820d0352015c0c6891d076200dc356820f0a5e14d44d883e50d8e26140428a1880af06a401b8213041a080c1078421042228bc4b98933036602ac08a831b0f92166c32d888b080e04841f38057162a06dc33d80b716121bb432840b7840606a41068a2f042624cc1088973022a0c6c3e4859b015606cc10780370cb6222c203812107ce015c58a860d0d5a14ac05b81b905ce2aac362838b0bd222c444641b9840a086c62481b901e106de3e486ad0eca1d8c58c88eb0d8a05e41738aaa822b06a41c480ab0366084c499821112e6083451780370d5a080c107865b1116101c09087c5022a2c54177805702f218a42ca88fd16221c3c3928b18822b00dc32d83da815706cc1098933042225cc1068a2f035200dc3568203041e10141b1836f06ce0c2c18d8ad70e8a048430687270e5a0e2c58885e90b2a045438780ab11f6021404388b1155626c429a86c7162906ce0d480370802100c1dd81b7076e06cc1df8aab15ae2c643628b1508c6084c4998535042225cc89b85950b362c44396831a88c72aac56b8213126608444b9841d084200c4019803514fa2bec11190f5052504be1778535025d101e31c840f21660b221c7c5db0e19081e29a8207087903ae106820f035200dc4458407085e063c1c781210c061f1410989190bba253c10182110e4a1c9c09b8a2b1436165408a836701d510be0d48407129e00dc44586ad04260834101820f0422243c4c8838f0c0a04843e2842f0e4a1c9c09b89cf137a175c2ca8367022e03ae61585b71842156c068889b21ae2ecc40a844301d605da217c20d041e26441f38605127624f42ed842f0e19101e01b888b03521ab4106820f032a066c1c781210f0a180c1ee840713460ecc38d842f919223c2203c20d0422083c4a587250e4e04dc4cc898d022e30aa1f2c20d041e27c40c68a4e87b7192c21087672166108a1c7c74111550c6e0d4831b162d0e2e0d4820d041e26ea18dc20d041e2552185c1a9041a083c56f8a21031e270a0d4c0371116083410781a906160a7416d8037045e1a92185c037041a083c0d48647083a192c210830b05360ad4629831b18d212e426a86cd18be194433b86690cea315c635849f0516318c23d88408637083410781a918e618e420782c906160c6c255838a8637083410781a9006e08bc5dd8c77042612ec634831b09ee13cc5f3873118c50c6e01b8213041e25145a98b0913d61de4042808716a22abc3678b408617083410781a918e60a741628037083a084c210821106162f9c02f829b18ae0ad4629831b18d20e2c06b81bd0046009c5c782890aaa30b463182610ae613cc4b38a07027e14c21c5c6390c960a14290431b841a083c0d48037053631dc31c840f059212e4367877b0f0e1e04590430b881e0a7401b8421015a0b84175c67711550a162c3855483c3145c25d41c385de1b8a08cc2ef0a6a1e72068c4dd0971019662f86470c96070c031c4a1016100de01b829f053500de106820f0352018c0328c69042600dc629842b00e62eea01bc20d041e06a4031806503c200dc3ca8c7701a204643be877b160508a632a87670d41070632a87670d45046601b879500c6083410781a918ee034403281e1160a1e1c5a24037842a0344106820f0352018c637806518d2078410982110f321aec46288c7106641e40e08c5f208a10c410e82210aae11d412e831300d604dc5c78c11006e046448941c1926e0a6a068c20d041e06a40318c6f00ca0784109864b0c8213b4274801101420a7c33080d118ee1e5c3288795053a1ec437b8799029e0b1463986bb18d6230438485590dc90346107820d0352018c068872318b5034632080650c96)) (q (ReplayFast.packedGroup 6 0x83c4ce80370c72103c16487891346176c109890b00ae076c4cf853501da08444a586470406192c05580eb134203c467b8941016e1abc2ff8047132a266c4c98113887240c2078c20d041e00dc4ce805703b6267c31c840f05921e244d185db015603ac4d08213121614d43e580ed0c8e080c325867d132603bc47488b10bfe266c22e849f10ca10e425c40ef841a08441078b3d129503ae1068211041e252c3a28743033902ae1078213041a242c29a82ef01da08444a5867b0156264c01a8047016e26843a287430d2a263c0b2899b00d6050c5c640b786de1d8a023c20f042608344858211129600d429a82ef11ce23a446b8047037502ae33d820d0422083c4a58213121618e4101864b21ea1a4c4c389a106d600cc4a087630bfe239c4cd8c4908ba03cc056852680af083410782131216015c29785350a5614cc4ca899f132e264c35f80b70d16194202bc20d041e03ac4d185db0f8e1ab407682131216080c05586db01de1bbc097899f11aa046486f85ff13360834108820f12961d0c4d0836f0dde267c07686470c9619bc5a586510ec619f432e805681df02ac36d820d041e03ac4d185db0f8e1ab407682131216080c4cb860101de04644cf40eb8f1203aa077c20f041a265c109890b0de21bac4c580db017219441078213041a242c36086bf1312029c4ca8089175d02ae35680ed041a083c31c8203081e0b243b9878913461f1c2ed80ab132e180407740ab841a083c31c840f05921e244d187730d5a02ac4698c1d071d02ae106820f0c72103c16487891346176c3e387730d5a03b410180ab133617fc077c8b111f60e3a055c6ad041a083c109890b0c8e192c3a1874d13421944860865d016e267c21e867d00af40c44c940378c720834107840f006e1ab40d4805701de06540cd81250242044c05586230c4e18044cb811513460ecc37488f911ae03c4097c20f0426083448586db0dde070c4cf4115841a083c0d481250242015c077819b032a00dc08980ab0bfe266c3a686510d960a6a089c77301d7196c20340ab841a083c0d48125024202ac02b80ef032a08440cd894b0b36084c48587c9006e1ab431c8203081e03ac1fd83d707b2263c4c5812f0226268c37488fb116214d408a899e822700dc05587c90352015c077819503360834108820f1296166c07583fb024a04841eb898f025e044c36883ff0426242c356815b132a06cc04482a682b71b3c14d412f841a083c2ed85d9134626543a786c881d7083410781a90156015c07781950422066c4a5836f0b36084c48587c9006e1ab432382030c9603ac0ad8985075e044c2ed85d90bae268c4ca89990d86267c097867b0cfa264c21b86c90cea127a089c8fd0d5a0834101820f09461ba408989a282b7083c109820d1216080c0ad84a30a5e14d44ca86c7133d056e106820f02b503ae05581a900ae03bc0ca820d0422083c0cd894b06de084c48587c9006e080c0bb898501d6056e2ed85d913461b3c4ca40eb8352083c106805701de066c10180ab0f920654109890b0422252c1b78177130a166c01b86ad083a10840ad89a30226119446b86c50d96267c177820701d6086c33d8987075a263411186510cee0a2a0bbc3af05ce05e20adc0ab0352015c0778195041a0844107819b12960dbc2cd821312161f2401b86ad04060ecc374817911f60bbc17388b1133e261429786c71329049605581a900ae03bc0ca820d0422083c0cd894b06de166c109890b0f9200dc35682030f0a180c1ee81251346176c1d986e911f623f445881790a5e14d41738995133e1b1c4c2412581de0f7402b86030f0a02ac0d48195041a0844107819b12960dbc109890b0f9200dc10181250bb2265436186cf133e261417783af21a5049601b81a900ae03bc0ca819b02260f74301878501560834108820f1296166c3e4820321f5044e1078213041a242c2978535132a1b0c4cf40ef80ae06a40c980ee81eb435c40740ef8352015c106820f03322642075c67f087902de32584210dde108a055c0b700ae06a4055818f041a065451985dd006e1ab4107864b0842196c445840701d6048449d8603127a0efc38788f111fe03bc1ff896b0e3e1a6c36d842281df02ac0d48057032a063c1068a3301d624ec1df85dd006e1ab438788f111fe083c32d888b080e048449e860301de0ff43b040ef815606a402b8195031e083451980eb12760efc2ee80370d5a1c3c47e820f0cb6222c20381210f8a080c0bc80ef07c60c2a077c749115502de02b81a90156063c1068195146608444ab82131232177401b86ad041e280c019865b1116101c0758121127624f41df870f11ee093418c8a2b0e5a286c08990b1185502ae02b81a9085e02aa023c20f0426083448585330422252c2cc86390c96011c35a80f3090602b422884fb0a4e265a055c20d041e25a40cd89a080af083c02b89d3035208340cb899c80af06a401b86ad0426083402b8943031a247405b812501560ff41c681c50636166c07a838b128e056c47b88f9049a31240c88177036201d407741918352015c0c6820d042624744a180b7024a02ac1fe80370d5a0e3407a89470716056c47d820b147a23e446b83d9142e0f5c51280310066282459f867b0d3a10f41f240f58352015c4a1818d016e0494055820d041e0f7409083d9142e0f5c5128213123a) (q (ReplayFast.packedGroup 6 0x11ba37cc34520cd1bde32a8f9e8c3b1d6c1fa861c8deb11fc0b6826500811bc613282448d97198436546ed87da07f2374c70901e11b8e17e885a8da301e47ca46cb8cb63d422f1c6610bc51b2632a866120091a4e32d86928d8b198c32a8f268d37198c34d46c38cb61b0a35fc65b0d7d1a4e33186928d87195478b46bf8caa3f5a35ec65b0caa3b5a35ac65b1ec51ac632a865b20451abe0388dc68d5701c46d046a380e237e2350c0751c851a7e248826909f220ac302469d80e63c9234dc6551f491a6632a8ece8d2b198c34a46979d2201c46cc46958cc23c82349c6551f591a4632d86551ff51a2e330865b1bdd17a62f485e08c3f187c0fe452989e214a233fc5d904c620d483586048cfb195432d8f688103020421a463780de389a2f2c2630bca230a314c0711e890db648882db0a2e0db2313c6630cb6372a311c2fd0e4118863dc87c08c1b131423b45e988f6423c41985e88c170a4411942a9a0760aa414c460780ea3caa302c317043d180e18b83450c0309842ffd12b043d0f963cc83e48bf711ec44188770bd3115c2cb84768bcf1d7c34345e38caa196c80645e184c620c441e85dd843a0a3c46145db8caa333a2ecc3451165175e32a86611d7916ee1a8825a8b6f0c4c10f45b580ea3c7a2d9c16b023d166613187f68b2329ec32782d300b606dc552805e8b0311f4448457f8e463e6a2bbcf8b04ca3dd22bac7231aad15c622b8a670fed14d63918e788a6712041348ae687c70f8c35c45318e463a12297c7231cdd14ae3918e488a4b200408f44fd88fa115a27bc47f114a124226ac3a50535132e4778872899311f404940f18dce03c446144a386b2016a24cc269092b05b4240815b15960102248c47f091b09a4562448387ee07f202cc2bb00b111e603c8e7088cb11ec8359053094a087423b86b30d09086e23d826304360a3c02e446388f64542230c2d504b5112e15b89248887028405285fb03a110f62ab88d088731844442443784c60984690442f838e04d2203c39b06220fc414e440581421f5c054438b89ba0e2c44b440386f6168c85a4401890209a446843ff841e084c05043d987960f241ec841507960f2408680a087fb18fc41843fb86b209521c5c61113f20e2c31e852687cf0f241e0829a87cb088435d83e38a5a20b21efc04f08ad0f761f88038820b041405241cd801a073415b80a087b706841eb43d98152150c05041f189a207c2073c50d0b02039a1dfc64f077d0f5e1e281d0877f15dc15f8550877b12ec46d8a58876f109c1a883b687771ee43c743b9803e09621dbc27904b10ece43b8432876338c471b84f31c5d0ebe1ba8182875b0bd4086438f8d2a1d5a1c6c2d515750e2e30889f9155214f429343898fc2087a1b7c02b091a15fc238436b8bd617cc25c4369897e12c21b1c64f091a1a4432686130df90d0623d84588637003409c43198d0222f2185c50309a212da176c87908b10b9e2bd855085c70e9418742a9858a0912147c29f15e10a362e689fb04a3207425d424f8bd61932126c021092211c2114c3a3061d086e23d88c30417207c219420980f2389a103ce5d097e3982102c26308f62342101c47d04c223420f8c4db0c9907be15682cf053107ae10481f083bf19ac40641dd802207ba0edc663104507161f58ae88387001483b41c185a22a6a0ddc669045106e633481c0836f00943f141b58cc200542b8844c83670a3c20d828c8363125440d41a9801a23d20cecaa715a9066e3348858832f083431041958a8a27fa0c8c2d515650616108818481db197c076408987de02220c6c65f16a905e62fc8a1082ef199422540998bee02620bac5fd03d5056e2408432825f096412d826f04da2c72092c3d1024317d415041198cc60cd411a411589f60b1c2984113881a106c1b040f38726214a078c843107103be1ad830c81db003c160823681cb00840f340b78a7212da044c78d00af184c1644047806e0834107899d008e0834108820f129603b402b80eb13461f1c2ed82131216265c29582030c02128c40a80b713420dbc45888e90c96108404480e503ba267a072c20d041e03b407589a30f8e084c48589970a56080c2518341116223ec17780f30172262c14a8989077a1ac43874089841a0844107894b06de015c07589a30f8e176c0768213121614ac1018601088616ec45888e90c8e10743258421006200cc01a89871326250448b83690cf626644c68293095210dc1118429132a262404480e4816f03b41068211041e252c109890b0c8e107432584210e8a1d0c4c7899b06c6050c0ba8031006600d44c389930d3e129c14880ab8cea2b32023c20d041e267401b805701d6268c2ed80ed0422252c109890b0406076c4cf87cb05de14d402386fb0dea262c32880ab13421d143a1898f13360d8c1ef85ff04360ee4395898c81570834107899d006e015c07589a3008e1bd432886db041e084c106890b03b6267c29a82ef01da08444a580ab016d03ae20b86410f120a8205bc96f016d02ae1078213041a242c0ed899f0a6a1f2c07686470406192c33d867d132603bc47388e911ae22c409785ff0d5e266c0898994808f083c109820d121600dc4ce805703b6267c29a8211129618e4101840f05921e244d185db008e19443a0874d0e9e26844cd898f02ca17fc0a18c4b12821c246234047841a) (ReplayFast.packedGroup 6 0x84c10780050145199e16d85208a3b162c2aa44698a3a11a4654451d84c20994645424b8c8e192c22884a10495119e323841d0c961084253829114e11116106820f034d0eee22285528483162c0c7c16f0aa9050e2b58a26828305bc01b40eb841a0844075896d12b205144bc40eb81d62b840a08a2281d7050c09f8a3a816b02d449e8cc8816b24f4667847f172d0276109820d0a3a1cc2036c06d01d61942036c4290c961904580806d082e108436682c3013a000c32a80b481d703ac03684290c961904580841d084219a433a80b505161b72075c4290c9619045808417084201b4471800505861b34864406d81d605bc03640eb88520156325864100aa13a2036c20d041e00dc0d382950852192c3208b01053e12f4036809d057609040758b8500ea2e3a075c4bd041a083c0d38003048212ec07584670aa903ae01b8639083a192c2108527146e1c84149818f0ce61bfc07583bb082e103c1fd83aa848312ec2788213041a07a454b85170482053c0c742418c96108420f84290c8e12840dd894080db12ec278820d041e00dc0d382950852192c3208b01053e12f420e8213082e108416186cd0d8e01b40f48a97051209040dc89408483108420e82890372063e210841d0512192c214864709420834107893d048211a45738a0513522a2c0c78c528483322c1208ca888d309a41328c7a80db01b425d84f1097a19442348667127e01bc600889317f125065d18893173524fe5e88893179901b625d820d0c72084c32580d50ca242cc03646678c72192c33586670a4d24f65ac8ba308fa337a49dc38105f20a4218ec31d061924de31e84a6926b0ca4331873a91cb0fb44724933844e060a496c359169a2dfa1fdc67707f5249e1948b7e924b095412d801f0525247612c82f304b5246659285930541245e1bd830c844f168c2d485508447088c113873c87e30fc41f5840b08120c4419c41fb87e6059c0fd49158cbe08da480c54109d5239e155827f046d076e19481da8e3b15bc09c46b38ae61542317c3cb035d164e2b3855286cb0dd448042a784c611ec4498a690d66115c0498879110641ac2529085043e1a1c12383b506ca164c04182a711ce1c72153c2e90c5e0a9a359c8930d6629a21eec37109aa0f748554913869a0c7c186490f8c7e20cc020843302d6242e2ab8138920f0d7c0148258920716f4132910d0ef924062d18bd891ff17ac309864c91fb098484542d982120a1c24d806a859f0b6416748fb925a149a47cc017165923de2c185548b3b0dac2ce48f5863a23c61a6830c91df17b42ea48e9865223a2094ca270b160d6c0778b3b02520592475c66f0e0123a633182348ebb0d6433b875c91cb0fcc18848e185620a6a30fc0d50c3e0362129c02504a515262a484228bfb17f40e948df8bee074246ec3a3052d235e15582cb0531076e0ed830e91ab1f9c1308b7d0081234e2a880010cc2232217bc3f105ee109a063c0a30a7a031c4f3425184a212e22cec59d07792326464844c86ef0dc41bb87369193113c5588552918f184432648bf8cd6131a147c2610fde0a3c1224865866e211a1f0c47d11c90ede33b83b683d70f840f5482d801e20b20efc02b03bd20a632d886484e3007c13841dd8cf6077210bc655042d0b7633b82dc894719dc25146df8caa20a2199c013066511c633a847088c319cc230436f8cd60dba126c66b0499067636f819c9163071c0d248a585aa19cc12b42cf859e109a450c7a70f1d226640f815a81c3120413480e08b7719dc01282d314f616ec44c489f84c6200244ec2b501c5214632782db0a2e0a6438084b705fa214244dc50f222521262a2884883231ee40c84591804a16423cdc6590f350ee6336827d077122660db82d305ba2a82288c36106e61aa2237c511004e11ba030c51100c122463d386d88fe343b43f88456911b01c46d2488b80e2370a434c2b50f4e1b4a432c7a705761b6242dc0751c89216684785e0909b11ec13180c0908316743ad482d847208ec13782bc85bb0d7416e825a8f3719b43cd48298ece1cd21c5c38b01a1177684285dc904701dc0378de485730ae41cb829a8b6f41ac2db481d85320b34531481b8576137436a48158f4e1cf2407c16d029520362608dda900344ac10e43e387c60872292c525043d1f8e89586048c331864164461d8c3a1d521f2c31307c91f860e981368f9b1d7c3e6433385620cca3ebc0731b5d09c653f82708fa31d9c39d47cb8566038a08fc16d0626047a3e3c48104ca056c5658ac48f8b0acc11d41258e76049439b47c1873e0a5a3cfc7231d3d09c6567889f04e222fc12c823905e20fc45ab84268f3b1d9c3aa479b905209cc11c8b2f046d1e5e2fc84ee8f270dac2a646f78cc61bda3c4c0791f391e1e1c98a0a8f0b01d471d478180ea39023bfc16d023d1df62408ac48ef7196c32a8e808ef309a430288690fed1236240848c8ecb09a430247638e463f523b0c0f708851d3e03c8e508e83196c3a0451b8a3614243264745890209a43fb47438ba612e21dbc2cb076d177613185dc8e83195480d472f80e2364a393c4d50df642aa392c0711be50ede16883b68e3f01dc7f4471b80ea3c8a38cc72f0f211c460388dc48e1f01d471e470d858e230a37ec4810b311bee14f82c50bc915f603a8e14891f195476344718afa123c238446f83d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc01986a503d212ec27886410c9600dc2778047097a24fc026c65301d100ce019816f02e100ce02a8037008e01b4320864b09d613a41ff804d068e00cc4568421081e19d4031893d169619b4170404d8c82192c01b84eb0426083c21584e90c7217542a985570cb61944864804d010e01e4629408780aa00dc02384bd086a21c443b8079207641e45c7828f18ad013601b804700da190432584eb07fe084c107842b010e015403d804d18422e7c643824b0932336c3358ce8810f00dc02386410c9613ac00681bc80ab1904325803709d6063c023c087016a021c02a85b1006e083410784170c8201c403a819903262f245fa8047134a137401982a119ae1ddc4d1408780aa16c4666808702e300dc3238639041a192c32087f309d502d60758c5e80ab05bc0268171179200dc05a805507fe00145cb800d183605b43238639041a083c32582110fe6256c4a9818b18bd02d60b7824117ea07a40b88bc9006e1374323841d04260834107864b084210ac54b81ed1902327c20f9049172e12841448261037602d45454241848203ac03a8c5e848301dc66641718c82192c01b807b09d603ac0b841418ade0cac39e408780f2317a01bc241006e021c0a08c69006601dc5f34141806e083410789ac813b196c4484087806e00cc1d240378c72084c106820f0c8202740438141031209042ea803704ce029c0de8295000203541d2c07500f22ff2133c079179d05061208087013a0834107816f034e05bc01b8213041a083c5dd8c69014e06f403b8295000203545f3408784820504039808682832a4c0a0424182de12e204ec141152602745e4817180e2317a04ec141152618e4109820d041e190405380a3000205c42ea8037013a0a5406a41718426083c36680a7053e10ac10684b9013a2a5c0b882c50c5902c6210840f03d202c20a0c141041a083c0b781a68283103c20b83ab028107ae00388e2809b09040f58c3f009a2edc03880eb185905de16a8298809b09040f58c3f0426083c03d804d187206f40bb8c3b03d22f8c120816f00ea099a0dec213041e06f20c7c005031e1b321a3c64b0c82194485c865b09d10bbe109820d01ae00041ff41eb8956090431c864103d6313c1a382ef0ba90d1e120844500f230b2177ca930e4630da133c445185907ae120803300ee2f8a0dec0a3031f01b41ff417784822edc61c800504962e32098c213041e10aa075c5cf088902c628782e0813b317c03a8bf4806b0ad448a4033883a084c106842104222a5c019801b037a053c01a809d08be099a04ec14f0066084c00d820d152e10742108624806b053c019801b0426083454b841d041e192c32084210ca200d436e8667051627ec215888f0cca13ba01ac41d0426083454b82110066053c0de84210e160a2c035845d031d00ce01988bf0426083401981e9152e00d4652816f00f200dc1d48c56810b19d445540358426083454b89410066009c0f4809d01aa035c2788085083a10841488035004e191c33a858718ba248a01ac241006a11a405882c504821074106820f081e03ac5df85e50e4e0a7c1b08bc713060d145dd8a010316269a075c2c500e6321c2f2829f1306021e0388c68810b192c2108423083a0a44109820f0c8210ac04280eb09da04c4043847502ee02c42408ccd00e62f22098cbc300e63292075c213041e10ac3258641056a197c36a8237002e13aa043c213041e10ac1628087016333a40398bd0810f084c107842b04ca091441e88390c7e210c562808721da33bc0398bd6810f084c107842b0c8e192c32080eb095213ac4d48a83010e02c40014087810e00fa075c213041e10ac3258641002e23e43328237056a309427681310f4502161208035987e01cc5db40339282084c1068a970482107410784170c9610842078943128e00cc619814f0522218c4a5847f04ca312c211892113522a343848c47006a30bc21582b5176e021452e40359282250c210840f083a090420b8033029e218c23f8213128e083454b829118660994490864b1296108c54682ef0422258c5028c4b16f602b42f08727211e0d8422c845708ce182437081eb11fa0ed42f240339286250401980350cd21fa423e847f0bb6194201ac941128600cc23f8213041a2a5c20e820f08420a440758035135a31ac0b7818b03262822116c56d0aa103ae05a894708d215ac2204033928e2504109820d152e090420e8421081e053c148871901d60d841d284d500661d44234822d068d1d4610682110fe900ce1098211127225e40198a888e33251c120841d041a083c20789ad121a0d843a98751074a0b8c38c8650921b107421082910426083c233894516c611a4215890d068a099465f490d921a315a4a5c64b08420b6c3dc8299216619bc37f86c10e41251e323864b094e1fa42504945874a0c424a1c9410426083454b8241083a103c4a18361196e05bc01b83a918c6090461d8ca1068a084c107807900e2336c5e6804d029e02d42334943874a05024a0c20d041e26b45c78941074a250c01b4941841a083c4d68b8f1282250e2e68079173d199e31c8213041a192c06b866701a925061208b8d0426083454b8b93172a083c4d68b8f2162053c5c48ba30cfe2e442158071170124360388bc2806b084c1078211121a00d44a6406380f6191c325801100c51cc684082488d9b) (ReplayFast.packedGroup 6 0xd761ae83510261187600390468b4f0c8419281308a1b001482a41a186560c3c207856f216204dc18d81a10be2221a280c6750b0e2af430e85010b7e1e4a280c50d0a0205bc2d38750923b064c2a649158262083413f8232838b197c11781c5115923c619088f0921b0e8c1b8490b85b60a6405a80d891ff18d447f490990ee41e4438903b116f091c45b821e8fef11ec3fb48af868a240a2adc2fd037102860e380a0890713ec45782c71072210c37344398fce41ac829804102d610e21b3c0d7090603620b9c6610749045e04c83a9114e000c0d680cd07ee298207ac11706ce156c07a817291ff144c57b48fb9a9e3e5c1328f7687e70fcc09848f99eee3df423d8f788f171e2c59248d3802e093a284c477229a0d02243c509004e121c23648c9899a05ba40ac65b1029231e13185fe8c230c443ad87590cde02220b4c0010c22185406e406194ea163433a87ed144e176c81e816900c1228e2e282508c330cdc07182f312761cea1f7c75b0eae0fbc30c489b8cae0dba0d0c54b034204da1e7c0a3079e0292271c2c109c60272213c78b084d224625e809c90eb193c39d443b8c9e1d6c395830c851311ec326834081cf141425b406180560afc49189090876066481e889b00c2039c2df8288877719842b5844707761132432c22703e105ee2bd817b02cd1e0e8888783078a06ba431c5c911ed214e0118c5c8bcf059c507875a8a33179c3ad43ff8a320ffa420c5f302dd20ee00b8032819714f406548378fce2012416c32b0619100e201840e85bb19dc01282dd123a04c2401c02505b91fd630785d48fe711141fb81a4869313ec3f8410d821a18f40e8431d86920c723f6c0010fc319d42c387df8aaa1e8e2a8847388e6242430885eb057e05ba2fac3c5034217f21f4c7670fa217d439b423987d208ec11c837303a91e762d388408f3719a43ce47958016238a0acc4e702b116a633785a886e30c3c1b883108eef22b440d8a6b112d1d462a985510b7e15e40b747198ac60b9a37dc4c5158d032e06583ac86e30dc414e829b153200e205cc0b904890bce0098864806b0ad401a829b053208ec57182f308890f7e23f83df0f6d1b761fe803e8d9b260c37d88a68d57228c02046a98d5211ec41b46a98fbe3d62352c4bf116911a60d384690355199e00681c711e62d0c201443d890209a421e464d8ae62184219464b82ba06b204cc8670ba2260c1d480990355186e14d8299073e0e5c30d464788fa09845214641898a0a8c45a4639890209a4521462d84c6087a312d08f1066115c2cb84308ba7174c57741298b9e04a42aa45db8b12176a30dc2cb0261042e0858554839f161c2c58f08826b073c09a4403880604d2094c5cf0251019e23d80670c191826240826908ca0bb205cc0b9007d176e2aa802b0215148e18d87e083cf184400081e7089214e429183478aa216fc0954129868e154a075c0eb02be04a22d7c2ff0b5b0dcc09845a98f721bfa120c01f048116761d583eb053115de2b285528a3701e435545079d2e3b8c7918f591e8219fc79944eb87d20752019c033216d13561e184c3874204c224cc023227d122630a81fe87070e0c2d790b488d30fb4100404b809616b2233c5f30a7e05ba05ac5430169117e29b90ea88bb096c48e8b57062211161e083eb0261110615184c3087f1c241f144398002087c2198313121510d62e983a90f290b962b582e481a707d40f980d3053a2aec1d544278a961cf2210c57704c209a47de441f9aca11ec6b3441d95a2105e23f84811fbd103e2b7855087ff141c0b743dd89ce113a1dfc875044107ee0fd81fe86df00542b6836282e300a41af858b144e27240b340ab8cf202ac484861102dd05a630885eb0abe084c0b781710fd901b60b181690b5201b2075c1290b1603ac0d18554833319ac015843b207a16240cc836f0c220ed448485c302dd0ef630a861b0aa90ede1a2814d849220ec0a6427987460c4213ac27504f204c21dac551087215521d2c56b06c70d8c2a841dba1060912019c03303b50d8e01988c8859f00cc16742f780660bda1a3c0330b390bbe01983bc85cb00cc46942518066094215ec03307b90a3601988fe851300cc47d4267806620b2127c0330f35092e0198b06848300cc1db42138066146a108c033051907c601981f0841f00cc1b1412f806604ba079c03301e5083601982bc83db00cc58f41e98066214a0f2c0331561077e0198aa083bb00cc57541d580662a7a0e2c033038906f601989d8807300cc01c41998066077a0c9c0331005063e01981d4825700cc0954171806612220b7c0330c9904c60198426821700cc32784730c2224242a883bf049d03ae1ad8310816b025c08740b1806619d42f585871212231c239408782160b9451f406d86ea061a032c6612191018e33a875480ab19944a44047887e154201bc58710b900ce019816f217500ce01980eb0066011c01b84bd0c9619040b7805500c613bc35281e90976318c2788893009a31aa031c05502de00cc01b804700da191c325807b031e0ffc5c7806509760a640588679098e12a40f28c6a80ab00dc023806d00e201d402a818f07fe018c5c281dd0496300445f8bf880c7011c0198055031e00dc03683ff02621374323841d04260834325842103d20bbc25080630a2e24f420f8a9705121d9c354405580e2)) (q (ReplayFast.packedGroup 6 0x15de2df857692ab41e42ca4953896e12e428182f49243008c03645ed802e00d22a7c5ed0be6153a48bc0d901b6008c472c8e503f90eb62a183ac91731c2445c48fb8abe0bd232bc56b0a990dae29f849e83ab07541b841dd82de0dac3a841d592820e4c1cd81d503b913960b787cf09ca195c25348c980221f3c249844c89cb00442b284e48f9f15943e74837901e20dc56248b98de2222645c826c8f670a8c2f2471582620b3c38a87008ebb408c7d282a31bf1124e249816e89a7134c46443af875e245c0c146ed816e111a099c4df0926002c09946df8ad60e8233cc16f032616142aa40ab8cf215440558554866b248447d833504d23f1a35fc06f1b65184e26284cb899610c217ac5c505e9143e3098af689b31364267816e88cf143c25b850f0ce2161c235853f097617142338750866b098447d426d84ca1a12133c26d04de198c133833502610f963e883e50dbd1aee25f86ba8d7b0cac18746b1873604c21b4c4bf11120da21a3cabf0a421ac41a385528d630dac2d2816e80730b3416b8039088a0a6a1dec3bd0dd91a2e03a8d8a8c9b01e403b8d8681fb04c40f4801b01fa187a165c2cb072604c2055c02d0155189e2ca804f809e1f922fed08f1066193422c45df84d211fc56187e48a33152c24ac75d0d2202221e9c39313b604c21abc5170b2d0a262b9851881eb03d434541378012238a07ac1370f661ac432d80f51bb61afc22e84810c4e09a414485bd106a23546d184390bc50a26189833b060a0c346f441378cb637d432d80f50512376a07ac65b026e1af41ab81370f661ac435f845d0902189c13485510ae61f948a888790fce414c0208adb0bbe03d21abc65b0f661ac435f8627026e36ac1ab8de9062e0f4a09bc45d0f661ac431382690cb604dc2ab849507a715bc6d141378f661ac435f831308ba120431382690cb625346fa895310f21f9c83584a50efa01043db86871b4605ac14f875f026e1ce41e98175130617f24a9c7b30d6211744a7c6b30fc9253601687e0900f159c0b747b38cb61b0c6fa82891bb6007c3d9872d1bd11ece32d845d08f61c8c70288070ae645442ab821110ce1eca45bc0791b75201e32d885d157a1ece6dd80791bf50a26313845d0cb6098c3bd8de9051221e4441906b210a087c18282468513196c313845d0ef637a41318341051215cc43b840f20f218146d1477b84c622dc484874191060a22361c0210bc51afe313845d0802155c3138595105640fc32d85510ae61f942c38df48d7b36ac2ed8df48d63196c6884693a08a12fc3d9469185aa0d641fd830d06220de41cd81de8cfb0c8c1ca45e38b0e042a2cbc64f05b60a64360870088bb165c358845d00ee1dea22ec45d0b221afa22ec5970d62178c4aa904908b9178e2f18741004e165c35880030cfa1af4006845d80e6117233ec69304c2165c358810b0bb615cc36180790cfa24343488605068a20ac403880e8bc725342f1847d110621dc32687c2851f20c441e828e8b2f253c43b88830bc6193c094867d00ea01c43bd845d08de41243a0895508fa10c42cb84fc929f1a4c83c908512ae1afc4a7828f12a9253e4a9877b20921174038894e92af254c2c8877a916f421483c88b692ab195432d8d8092a701d44a7c1290cf9117632d86551c010d5e014835708b9253684290790d26164414786be92471544491830c9297196c19590b1081e15bc186830f0f16248e3a5873888bb193c22e830c8b47168c4914949804603724a3c2b70535204e04b88128d9f0f44367892a86eb010c1ba90b4928723ac044494186e60de4186493f83c22cd428b891105b6291c05ac299016a036a49ec2b302ed067e1cd89130261053606c80db00460004376819f014502fe14c8abb0d820bf4311830b058502ee05d814d017e297a05dc0bb110602f422d40bba10a02ec124493b80e237223f9c51502dd1e962b085790a991d3e41584f91589197e3a78e2889cb139422445dda0f21772097c35d025d0b2657e82c88837106c20982c30a8b167414d4403880604ea17ac5bf02dd0bc625f90450862155c23a87a480af1d9c3cd875b07ea015a15fc2f105ea110a055c5eb057e02aa250c7670caa19a40dc86a70a8a12822cac269043d107e20687f2822f174408b40f58b2a03d220bc417083d0be617c91208a03143c28040ab805a02aa0bdc01d02f5028600680a087d319541f440358cbe00d222fc5ed08bd239e00488e691c30e4c4704271801209c23e8c6550fa113ae1b984ea8f170f1c3c544678b4a119a245c66d156d11c60108470832f06740cb419585fa0652107c48b041d0f363b386550e6a0f343e8428d8b4a161c245879b051a155249cc6750cd209aa40ac2cb13b51aae23f82650d561f923c8cf45068a3cda344c2a30fdd152617a89f705c1039600d80e48123150c27684e9012211322a3c53b0e0907960f285450da9147e2cf854702dd0fe606b851f07f10c06180854887f3142c0b741ff8c2a0fb40d181fe879336340128dd087432054344865b0f4e1cd41be83c9055e04c41d08791053a0fe401c49238bda183c0b74689813a196c3d386d30a821cd4455868921662792490c8fb1ae6098c6ad47a58dbe1e940dd462b8cea18aa443c5c902dd1e4e1ad858b0c211cb65bf83590cee1172308c30d0aaa1544171c72d0c210af64a282bd05c5) (q (ReplayFast.packedGroup 6 0x177c3e6862680773c9402080c10ae600ec2c5835906a23b947a1807d1e9a1e5444d8d431d320c5c40788050ffa1dfc2ab818680fb00ec06083510e96160c2bc866d00fa09f4245865503721a9c17b849b100e0f3203ec429007602bc7ab8d4308fa350c060858b1dca15e40208573015e128412e8277106e0d7474c856f079900ee06083b91a860c1c7a1866d008215cc32a82dd1e9a0b942b5836f04b6096474c825d04f60c5c0b08ee502da20dc4078475100a432c3f387fd002200ec08d807d1b6d0106020866321920302020c0411e9a3c9419d83071e8603042b980af1eae0b94330856b06de3a6418b81eb1ec2189c6a1800b089a11d422c88790cee41ac1c441eb86760c1c0208f4d0cc20dbc2b582e5018219b412c827b030f0f3419c87d082c319841b782e50b0a15ec0c3816100b621b2020cf25074a3d840578f5708f60cec1838f43018215cc633858b0cee3b941a08343067e21e43f3906b094a01046a1801f04b2097430281eb1d31010613485df0c4e01043db86850b360ba418a43a59e4a0cec16ec0c1077210a41838f430ae602bc7ab85790942097413d82dd06260c5c3e8856f1d310b761dc8d4308fa087c468882b0aae40fc27c83cd08aa00fc16e80b31c610c1e85b83071e490e1e2ab9150860f0c3418980c10ae602bc7ab83071ec2189c6a1801f0e590c1e06081b58cda131a060c3071e9a15cc79a814f1ec21b943d18f4301823c9433280af1eae1fac1d240c1815e3d5c13180c10fc611d40da8e98860f1e8c7a186e5029e3d840578f571e6a15cc23d8341109a0304398887f1e4a097442a87eb058a211c1898307070e0a723d1c6e5029e3d8479a85730f463c94057881f1ead1e8e2b98f35029e3d8437287a2903f00cc3f5c009002e350c7a6848104ca03023d1c0af1eae098c42680c11e9a11fc6a18751801605ca372cf3506761b947a190b70ea11df60b686aa8ea302bc7ab85731e6a053c7b0833b0dca3d0c18687511e9a3c94131830d062602bc7ab86610ad60d8c005821f009e350a3a8c313068221e4835862d216e3c92372c3450b163b92362c01b1c611ade24d816e815f02bc7a686498b0e1ffa057c0af0b1f19d484e4361913216f2057cf250cea02ba127c15b103e1bc2057c94d04723b9421485870aa215542398021015d08e62c4802b0f4640f2057cd430ade02ba08fc02d0fda093a06fc7ff1e9902061a285bd0d6d00f6772816d1e6a20f4847863f0c8a192411c811f0102240c0a38f6103ae163c7ab847d09fa00f427880bd0cd21d9c3cd80df1c621d6c1fa80d706c20004410458f8cd61d9c3cd87ed0eb60fd441083608473423c2b987c30b0e3d5a040c83d106619140b6811f0aa2240c2ab8f610efe047432c83130472003c0408db6815f3a640b68f351e9a0984362858f2132047c48181470dca3d8441e88350c7e235401d847d015e3d5c71885510aaa19ac0138472823f0cec1a28f430aa20c342ab811e8dcb098412346c59e6a09843f5877d0d6f053c7b046958cc215ac85d87ff0e7a183c21385ef0ba915663bf8ee484730c3411c830e892b198c1254493890222e212bc25710de06e21abc35710a10b7e2498f2505be125479542df8ab21b140308d390d2a0b7c791847b0cb63ca46d680052092238c7138f1d06930b1c1a4449389261b122acc6c50ab23c94249c4930d3b018469c45598cb63ca434a84c50d8a0b7c791860d092a21c44398f2b0ab214b43848af50d6e0a7c10882991e5a0b143ba86e4892b196c32a849510a2389a310c1fb03e1125612885bf0b8a01bc6d6830b02de15843a8449380ee389c82482e2889f17042c9442d80ee389a171c0731b590b7e36280610d8634e2105c49709250526790800b0af2160c34a844f1192134c34e8dac81df15443ff855704563c82030c03101de3c7c3918f2d02923c7413282df05c63b740308a27157a1ffc79185571e4a3c8423f8093041613cc19d90af1e550b8e2078e91115e1ffc79042df84ca15cc2c585871dba3c8c1a2842c829303bc78f87231e5a19dc0a485730b0e3c8c23f87e510f2414c4b686950ca105260778f1f0e463cb433d894d0aa22af43ff8f230aae3c94790822b00ee13cc7138f2b05be0094259862081df03bc78e8359062205242b984950aa905260778f1d0e5a009471380291dba25c4791847f0fca21e443f87e721322574748816d029202bc01e40ef92e23c8c23f826501de15cc2c587e501823b7443c833b0fce0c3437a832b1d2103be2aa85510aae25bc76e80ef06b60b8a4b8c031129a161c0308f1d0aa23b742ab896f881e1ffc74887c71e4125b60ad84310aae12f41d089fb1e5212fc79247978972236c3cb420b848e11ec1054525862e1492420c537108125ae3918fda92d31c8c691496786e60d823e4c7231f990c563e4831515d92596841824683f715843f9416383f6058a4b0c47f20fe1bc24afc673115525761ac882c8303089c0c0495b87a22c9425c46d98a7612da36bc0cb096d194e36c86530dad255e20a82e08fe71d442e2855282430f1c09046538ca629aa2b2c6610ad61ffc09584468893005422440a9802202a2224c22d0ada04ac224455f825215b42af88fb079e14f425b455f8abe1594177c2ef0aa90d1e2248539068d169628287f283ef161401181f700d9167e2d2859f0aa1) (ReplayFast.packedGroup 6 0x2be0a090b10d7a0df41e38b2481030204057830e86fb0504858840f0f561fd2165c47d09fa235443c42779dd238dc4298dbc84eb220c81c4027a172009a0dec2d104e90646330836e809f15cc02787b680b70094169805b15762a640de4027804e06441658f211eaa09dc1e98f4f06b22dfc178872d0c220c4c7a5801f0ae6189c69f427783220b2c7aa802704ee0f4a165c191004e00ec1c482cb06fa10ec455835b097e01dc0898343033a1634715437d929a0cfa165c02700760d645bf82f10e5a18441888313003e00942b986a9074a1a44245875f06fa0b2c1fd825d085a087c415903f09fe11643438f58874b102c20683eb05260fea1c4c1912182009c01d894d04ee0d6c19f84bf06a20e94391865504e242cc151834300ee13cc2c08388874b195413990b3207e3d2481c857307490d461a88f2c84ef0d6449686910622122c1cd876f02620b2c13b83fa8323009c01d8191219216442544191804e00ec332894d2192164445586a70ae212fc2878077112613c40c883b08d4f01dc7174665836a009a31ec359128915a62e085688ae301dc71a450f80ee38ca1a0cdbd0ae2351a013d0b9004e199431e867b1e6200ec3538f3311563ce425f847710e240fc1a088930ae613c427985510aaa3cec44286350a1d1a9e33d82f08d271c8c7974665a172009c78e863d00763cc432882bd1e5e22ac79c84bf0cca3ccc23d847710e240fc449845909e615cc79d866d8aa21ca452b46658b0e199420783171d25199636185871a7610f42a8463d804e131c79b45df8cc242ca294d03b207e1ee4123824506760b1485785290e09166e7a387091e9115667a48d3d0ab23d1a2c6c7231c71161631d86330baa1e9228cc661048242ec28c87fe804f42e40134571a09238da2acc47f09e615c228cc5830af2129c31e85d489f3006c62e43899c720e246a4448b87de0c421ddc557144d009e01383bb1eaa0f4c1dd80271e42053c1788f4b1e9e098c01d879311563d440788f532166252c24582e3209212a603b8e2c89173a547708f4b1e9e06cc1358d3f08fe120e0b684738302258a1f2ce2d209236ca1e9c7231e7d0eee0a7803b004e22ac1dd83d305e20f9425f82f7087611dc220c5dd10ed10ee7b687231e890f9601d82f704fb12fc1f2827d01bf098c06f43e584c2242456342f785ee3d621f1c2630e12110403b814b0902209c59c826c87a70d6c7b482f10ef63d6a1ddc03b1e5212fc79382f105be3c8c85981131e550ee60f7844b080e04c21dacd490e4634f21d2c0570aa90e268248dbe86b73dc43918f4686a31c8c78f427b84c609ea178c58705e10d0e7b987231e910cfe7af87231e810c562b78a26860f161c02b828485e315542a883b5110a11cc315886b0c6a008425442e380e636ca16ec58d06b610ec04a42a7801a4152013c4c7007603040138651054e3d2c7a782e31ea203c47a987b900ee01cc71682dd1b6503c61318709088213cc24180f11b6638b41629049053234fc14f83de85c71ab436542a78076131c060802711560a9c17182f105d20bde03b80730bc2052c419882685e30ba47ad42e38f7201dc0398e331b720b7616d81ef0e0a16a42858720854f0a9c16e82e305d311ec2fe85e085c712fc1318f5d0e1211041f18077053e052c14c82c509250b761318f6f04f63d6a153cf6b1ed23d6425f84f30b0209f66a2820380ee01cc101427b88f613cc2fe82a710620872089c4f31125009e32885e3004e161c2a8828504721ccc394875b14ae1d543dd878d061e044c170829c84e721c446082f084e312fc1f285570d2644d43cc8313042d09062b583bb0ffe111c30788ee840736e48248e328337066c17141eb890216541348313121d066e7918f291c4e12fc8248ac71a71058618988c6829738bc6a090491b69037e484847681830b7c32840b98b4e0c3a057c03905390206079839b07a500f627d82c703b500ee04080c10cc642cc7b28f4d015e3d5c0a78f6108f6030401e8009007615442ab809309f61b14001403d807a0304041c663219100f66a1803d010300ec3ff403d8076020c79a80b91dca3d3406f80c1007a020205cc0af1eae3d3423e80c1144e155c1528f6104ca056c049887109f240ec52480b9209638c206fc0c11e86037c08dc0090065037e01d8f430aa2155c2aa80af1eae350c3c9861102363b9419d8f35029e3d841b085bd1e9a20f42b6863f0dea3a62060c16101823c9401d80af1eae15442ab814f1ec2052c74c831701be081423d8f3511a20efc33b825d053e22543918f67155a09020b0cd4302c23d8479280c1007615442ab814b1d320c5c20080de830f066c0c341618cd2350c0608f25007602bc7ab85510aae052c74c831701be11f4020820311a221dc79a825d0d06241c2ac414b8076103a060cf43007615442aa811b1e6a155c79280af1eae1ffc7a6814f0181046e1ac8519062103067b0826308f624242194083881e3a62020c47d086500ee2c58ee5015e3d5c2bc80c10cee00ec02085730cc609c46a180831ec21f9443f9099101e052c74c816b00260cdc38e40838cee198c138827309420b94469403b818200ec0328f4c807702bc7ab803b1ec23c94060857308f60d04284887920d6414c21985570236350c00f872d1e86238c00380051d3236dc18b80830441046e30486b500fb)))) (q (q (ReplayFast.packedGroup 6 0x1ace2b686b2811b04b415e86c504c600ac10886cb0dca1b3c00585d110ba219c2b9808c8dcb008c24c80c90c3a37841c28d0c8d9f1b2c01582110d9e076c7f088531bc91b3e015821100f21b366f28385209235a2365c02b042201ec038800b0bef174443380d581aa17da362c2bd025a053c01582110132002c0388de70d86214c1c28fe288f337b424c8eba88a70264315412d842211e403c812c85bb378c8248d66825b0b74108802b025a002c15e8efb08a63fa2096c2bd1df63fa42c485510aae0af42ee887700e204b42b5815b1fc10b76108814f1fe63c3c16e90148d87379c8248d6a8d6b37e48248d7c83b708440ed4693857a053c108869304221b34353c07100151a4e0398ff28a1b0af40a782111fd63fa40edc6cd0c5506e682a9000825b14346b440d7848621240dc40d5a09604b4888408d804607cc82591110bee023406a81db01ad1a1e12e84a08bef44442fb87828a1b37942868fe8870b0a3c1c28833033119b625f8eb28ccb15442b987c286ef169c09883770619192e108862b80f2002a0a8c1cf02a1156e0388dec850f0a1c2ad44f99fc2379427c8d68870b0e143e146038ad6219a244c6cd202900ae108802b08f3026400544538b1221720d6cb4f0359086e03b8e5a822f01cc6c640998ba2217404c83a9022e192c001406d8cd2114a015c21100ea00ac036814f00f239ec10d8e690a0e119600881728437177410d88830aae253a0ccc57310c20102036c06d033200ac03a821100f2053c68f8e231cf60af400382631cba1764001883504060b9473e84651cd101b603a819904220af40a7806c833301d410880791a3e00740b1caf30a0d00ae03a82110c5611e42ac8479006206240cc802b057a01b603c8e131c4639ec33f8e5c805700ac81e85890b8e15440b1806d123e102c244419988f2066415e80791c26388c3018e5c8c5701d4108862b00f2347a213d0b1081e252c35e832b084d18ae03c8075042202c4738420f841e18aa31bd08f0fc9189e32e836e8ba70ffc31545c18b0e19b22a3c7b90cde151c2d445718ae6103a238cf130bb24092058c021050a161c23880b10aa115662c3840e88a71d9c3cd84530ead14a615e8eae8a4b1974223451986760c4c2ff450f85461314573450780f201d439744a980ea38fa237c6371b5910fe00d83b0886b16046a6442d829e397a04dd04b013644421fdc7430ba6027c4c143e59e82119c7a443b1927e008c1d843e3a0f217ea1e9c743114e260c3678434878f11fc13643b18a2e242c59a43a580e201d46c4438988fa18921c2d08f051d076e27882c503b50df60a78de6869b173485d434188fa1894147433f8f86453402042f780e201d46ca427d8cde14a204bc09706cd09de2a4829884eb19d4237420584c6052e262814a8337250c381414b854610fa0a4c74d0f1d03c616d829881bf1e9c40e400b804e002c33b80df01e21a4c79e40f18016037c0138675067e00ec337834309e60d440a4864f04f603bc120847510b2115a077c3d31ea9037e005803b004e19bc33a86770292193c3c980ef01be3ccc79d8edf09e602bc74984f700e634ec03b8daf2092197a06fc0270cea002c1be814b06fa002c013867501be066c0778793007619bc0a4864f1ea603c47a88585015e0ebc10280810951066e0a58f4a81bf052407782630f26009c337800b06fa193c01d827504f63ba42c280af01be0ebc74e84c1033601dc1a042758cea1e4c337864f00763d741f18585015e3d6c1d7820501021a9a102c34d12820c843b58384833710a433b8031090205b449c81b312c503be3c980270cde19d40a4803b1e463cac03084f31a7203bc3a98311061a1e1c03b839b064203f4713414986fa009c33a81491e9e002c0a5c7510a310526013866f06fa3c9c00580270c9e00ec7b586770cea3cdc7ac84f3087601cc6dc827d015e3da474d822f115a0b2c1c9839b1a8a001482482bf05c1002e013866f0076009c1be81490336002c0a5864f0cee19d47998f3b1e6213cc1b78e9305ca15ac5138edf09ee41f469d414b8cde19dc33a8f331e76044c03984bd097e36bc4148f38801700ec013837d0292066c33a866f0296193c15e800b047a0f1c102826300760bdc13a86050cfe20ac03b8073207e09dc01d8363a07215cc3ff42759d3a1ffc2ee857304e90bde1318f531d2a13cc302882b00ee01cc81f883f07490816337864f06de0d8c0788f5280173cfc7a0826305ca1b7c001800b0ab1052e3938389029609ec17b867f062e3ba41dd820485ef3a74101840f1ede15cc25f850882971c9c11e82f71d2e141c18b8a2700ee01cc2ab840102950bde10182f71eb50e267a4827b1e810d8e1b78f51040715bc1d0416b82d614920cdc02706fa0ec401d802706fa0524327819b1e9e0dbc74d823d057a3d1418b856b144e3b9c3c886011a8a002c1b1419b876219d40a4866f1ed63d6415e84f30336080c7ac86a91a8a115c1308883210a091a0cdcf59047a1e447738a2700ee01cc2ab8e331b72024c82486a882933c9c0cd8f210c9e018469c856b001605242a6844d0b8e1704105419b9e4e19d479186771e3a11ec3378f2b09e6115c441908510f2414c15e8f1f01de162c1c48edd0df2066a1e3cf4b06de050c28343b18cee3cda1d2c3e51a7d0e261d0822b8aae08aa1bec669004d) (ReplayFast.packedGroup 6 0x156439190271daa22bc0588d7e888300cc016428d892614043f04063805a030401b894d1faa00cc0314037818200dc03a803a805b1924016424f8ec63eea0e7c06f1bfd018e3918fba805b0a1401680630a620a3429886710a51018e016890d00c5056e5a18dfe80c703044a683b3005619d418382f0805b093c33882390182093c23381cf005a3eec7c48fe10ce2161c3f085510042018c2ab8d691fe611040ad4501804235a2016c24f005a178c85941cf8182093c23381cf129a00ac2b441cf8e46140412780c1039e17042338671047214420e7c467018211440e780aa8b83119c33882391e2914062e0824f08ce030428080370b25140612785010e460d14046823d018204f423386712016161c3f085510042018c2ab8d7f06c2409a280c24f0e4614022e0c24f08ce0eca280c46701821f8401685311fa9093e3f68285049d11ae2e790b0850b19d42c382850a0215442e284b708d621ac0c7443984d2120421c44e980ea3cb21ffc3171d4d093e8a284e9018217047f08fbb1fee397416380c11f76161c3f085510042155c6b4824f07fe3fca2e0c4e9018215a406084e9228a16cc2c387e10aa200842ab872301823f548158d7f058e093c1ff90268b671c8c80545a39f12164e3918faa8b1339742b4c7231cfd157e3918efa8a233bb40468ef289d30844060894d005600dc1d9c075001500ae728802b1c850dbe3918e16849b1c8c6ef41a98e46373a060c1a900f2030403b836f049a00dc70c424d849a16242ed885d04960dd21b7c6750472030403b8e1d0cea08e4060807706dd030606081a980660932060c24d035200dc33a821500f203020d4c077049a0ecc255855f00e601e46c68e2b0566071432485870cea08f472c84e9035214441ff8e5e8abf19241d980770fda161c11e87231cde0ffc20788a91d0a385c4578d228a9f198c859424d8372093229bc7931ddd14c633885c10ca10936255824d0cea0a34294c90d05e10a362c38551050a17ac2c38057051a15842e9451b815e42c40a0867d164909361d9823d0cea161c11c840f0ffe09341ff80771c3a396472f85119c1a161c2a880b10aae1f1c68c43ff8cea08e40318306849b01dc295807707fe0c1c1d985310b0e103c33a823904990ffe03b852b00ee19d41d9823d041e161c20782390a6209363918e250cfe385a107c6750472018a085c56f11e5018e8598587049a042c14285510bd6083c86a83ff0eda1e7403183f50dde1442107c2850b0e15442f5820e89d3153c274853f0a6e11aa1d9c94d076513e61d1885711da23845a743b3876600dc23c43b3917e12ac1d9867505e319241784479895611e21d9c90d129a01dc27c83b28a1b1c8c72543b380ee0eca27cc4ab099b026432f40338fda00ca244c00f0065121e3918fc888f301dc32f40c1a13a030202bc66900ad02be4a580ae84831984120417982f2256a238c0110abd067e1c9819e857f105415f441f8816107a236c4cd0dd9031e00080c686f3196c43442df8cc60b7a1bac0730c9903d635680f482ab05541ba42f986f20be20a0c94b02810f6e2f883da811b085404644638cc618621d9ce4b0e46395a18dc31b1ee90c1e3358306870b1c8c78c436f8e46389218dc7231f050a9e3918fdc84fb170c2c942138c62072c2e1846883d711ec3f841db80e6370a0a8c0771c79023604c802b02a2053c10881b9011a002c0ed81eb1d9e18746be8385200a1b241b741eb83b607ac1a28f0f004601c46fc86b518ba0e1480241eb8fc6098403886b483b704b480a41678b16289c0b385570b6506e604c864a82a300ac10881b903b607ac109827d093217dc0158213042206e40ed81eb04fa12640058151102e01c468741518422002c01581b903b607ac109827d00460544064838500e211e213ec5dd0c3a220c69a83850fca1acc782421383d6076c0a881b90056084474680990016146c42990491d760e1469541eb84fa07ac2b487190cf200ac01181db02a20844153903d0b12084c2e88551090e11b4005855708ea177403883b308f10a9e015827d03d612640ed814f042237cc24486a683d700ac13e802303b605440f5427d83b605440dc802b04223a3478482a701321a9c6d441eb84221f84762416ba09234a20a8c1b9011a00ac0ed81510046098c3f1833b0b1615440b3855702d5054604682630c0a20ac0a7802b0422054404c800b04c6181441584ff2076230c03882c51b5222b48248f111a6a166423f8481039e1ffc7824151a07611c413e81511e1106e6046802b04220d1433f85d9113e231c41e8835053e0c4c83581db0132002c03881b90a36187414d829904061a5468782c505b637ec6f684931bf906e682488330312118c153800d00060a6406280a5097a0c6c0dc8d7708ee35c20dcd08f03d606e218dc56d214613842a885a3063506e620782e50ae61f940dc44639a560a6c14c8695058a0b6c75d8ed309262b6c4488ed0845b37848248d64811b143415e8463011a084436284f903b63f842f0908f0c7e1f942488573045a14a227cc6c50a1a1a4c15e802b0422076c27c46c5857a053c10884531fe5143634982bd08c6053c01582110d9a076c1c286c288c700ac286812d8fda4152046c12d029e084415e808d1dfa1b1400585d110ba219c2b9855708c642ec77b46c5857a023410880791df5)) (q (ReplayFast.packedGroup 6 0x16ec25a41f583ea0eaa04dc09b0b4606a612885bf0b8a051432181fa8137026c2dd85a30e46053c094834706a2412403881a88137168c391809b1e5a289c28e856100e20bd40d4822f89a2039a054c7cf09ce0aec11783d70151082e238809904163c8410886d08417149c04c834d00163e243f486610ad61b7c0328fa5144e3e9c7bd8eed0e120d140388dc700221f3c404844d09c211d40af8d53092e082c2c1891c8a4f02641a6862a88e311c429380610a36168a293c2e5011231742d180730351148e824858b144e07cc24c89208a3712ac31544839f060d1477843479f663e0c7788d571f620d1424140c9802a15b406485772146079c2e288d9068d14462e785b911b6185c29343ff81a20aec26e88ad0a922aa2124c4b90976236c57f852680db092403683ff1071140625f858086a70d4c09844838e12120a25ac14f003912a6016849f92560b0c14e840d0755120e23f815e87f7102420a82e115750f4e1fd83d283973ed43918f8e8137026c0e542e78ac20b9a0d4c1a91b8511c62bf8f8488df1c8c71e43878aaa0e1c2a9446d90ba219c1c3c573070d05762e7913f038e069c0ae87da8137173c04d91108397173c06ac0d50aa5026e04d81cb0fb612d42bd85a482d300040b488e501b9119e03c8f2a888305447c4435f8cee00a41af858b0bcd10063918fb287ff1ec43fc43bd8ece0fba1d2c3a3045d0c7e32d856106421dc439d42df844e158c18f8522827f225c45684dd0576194a084c4d912a5007600e81091f3a04a4791826d0e21042600e813f1f120b7c3c98eed021212cc213851a82133e947ca847b02120e9472190491b8e01c41b043a580ea0d86486800a82133dec7d281b31aa609ac132810885bf3dec0c88fa51d461d443ff87931aa615cc3be8eec827f04fc16f4347896e04d411384d285bf42cc09482df111609b618581d384a207ec17a419f85ea06062b187f2827f24340c0813f06ae42ca0c0c2df216504fe47883b90749007600e813f121a3e220afc8890b7904fe094801c820711ec1a440898b9e42ea00ec181003a3e2401d86a11f3a00ec7d280891f2a040c0d9826b027e1e4c776413f9aa6099423d80af021304f46a984831d4502be21380ae820741243574089807601c42328dc6803b060400e8f871e461e047918f9f01123e4c3c98103209235440d9826b04ca12041b8825107260ef42df8a05031626a40e88913033e07a417841039b8a01c479140898e22135c0088471068e2362030c56b0cc211b43f9401d8302007478f870f1e3e3e3c7c580611f0a01c46e1904904da3532030c0711b86011e26b8011101100760448109003a018462e87510366018400e80030192011a044c01d00c23174044893b1e4d022600e800300c212b40d980c918ba011e02381d30d39011e34e804708fe01c46844047827a01c434b8d09023e1df40448573008d018600e80610212040c57983a508dd040e0d9826b0d3a040c23d815f00ea3454132837104a20e945028393227e062c49489a880c300740308f2b027e2bcc0388dcc827f3ebc7cc847b036609ac6aa82650a6e355409e80711b9a44fc2418ea480c3018409f41458b4a136425b4061803a05140308af303a61e4c76e41d38f262232030c1b304d61e4c0308d30828b051409e837107260e6c47880fc828b04f40d9826b028a018469c414584d604f403083fe803b0b9400e408986e209441c983bd0b7e28140c589a903a6074426b844911b10076044801d0213216c793401d803a181c72340b7800202da00ec01d020712a4790401d83aa007205bc37104a2067c08182ad0b8a0d8200ec145003a167c24f836b016d007623d801d0802389c27d82c706e21214049839b0676155c18686110fe623c441685a70af204240c1806a880300041d2837104a20e4c1cd85c511e204c408182ad06c301ac43280a4828b03ac0174089803606cc044813f9e4e0dc41cd839300e20d846e44089803609ac01180891aaa3e64777847f04ca0dc431283bd107a28142de813f028a1aaa044c01b04d6022469c83ff80e20dc4684839307360d8647880f302620bc615682988113008c030c06104ca11fc108826d06e209441c983bd011216fc5028a91031626a40e8891301023e6c3ba878b151d09b623f83610c4a20f445d86f10dc209b20c0cf7b02523de478e82f10302006c1728f7d1a9611fc7bb80711b8209442e2836109e212dc1f5c4d10c410d864498093097a155c07387f283033dd478e818118ba01c46e041819e3a23e43c98eeb00e23704579913f06e209446a5826b1d4206041de83db02da0c1e4a8818b12b10bc63c28f1c85c7196c36a428d872e0a5a142c0731bc1045e03b8116849b07a414e42398e46409a096c84b101900ce7e78d5d1ef63f140198400804304b4010420f849a374208fcdc904ca3422060c07905c502c60398dce815703fc1b3406380e200ea01bc00f0f8900ce1ff8f7a80430a14010402d85320a6c1f589570b39008622086490066030433a82391c46161c72e802d1cd202ac2a887df1ca2155c01083451a3e0d841528e7a806719240168033006e018c016811f041d00de0318037060d018e060803700c619d411c8f1505e224342af4063805a1ebc016803300c600b40608675111e02c47f08ff31fee3fd4163828c8163030401b80630b66) (q (ReplayFast.packedGroup 6 0x24c45d85570af619540b84199825235a20cbc1990422065a0ccc3d31ad1065e2368fe0830f01dc330807f016603243ff856b05ca064404485731ad201f40c38ff28167065c05980c900fe066404c81bf0a5e1c8c33b88ab1d0e12fc2c084f31d1205dc0ca829f0a6506fe04c8968833302cc33087ff0ad615cc064886700fe1c8c6918677115605c403e8e84832f0324059807f032e347c0cc8e6908da15a20ccc56b10ce15a20cbc2110112173c2a985550aae15cc4b48723067e39ba0cac14f1d0902ce03b80c900fe1c8c05941718ece1cd41e68918817b11f4847883303321152059c269013205c427884fb016602f40948481205619cc0bb81bf032e194411f8195123505c6134809900de04a480584811bfe024c2ab85510ae635fc80584510cee05c42bc84c71e2a199c30484970d0e409a134c0890ad611944338723039d09561ef87b704d211fc05986dc82e305c41af419f8aae0a7c1df40418b9e204402040e1833e0942064c0c900fe11441b78e2b1a7a0d1c03081b51e7e3d1412a82690bf63d2434084fb01c229a46d8838b0b350dbe064807506de01e472e436f80fe03241b743b585d639821b7cd1908a2019472c80711b1a0e2c730836f1cc605dc14f83e308590dbe1c488bb029e397c13487f684ab084421c41e789f613f2064c255019214a42c640c984aa0dbc0f3807f019206440148001081e42c420185730c1e17c42ea8203036a01e468f8e691cfa182473d40c984aa0dbc03f84510192084420781b50ae60ed221cc67305aa0e342508650876b1c8c7378d231d0a19dc45586091d0d09561da80750a5209541a143b586de079c03f84e900ea14a420781b50ae613ec22d887901de10ec21c83b489d3114403a80c9068d095633982d5071a0a741d5840b081a2a6412a81b50525128614e83ab017e2bf437f436f83ce1654274836f068e1284014831700f2347c7118e6907fa06d473d436f89d2079c03f8211005206d41b787231a46389434f8e8489d315fc03f807504221e7c39184e88b2b0b940f3457f80ea0d1a0f3c1e70afe0d1c2ca82110b1916560378211227e1c8c6df457f83ce15fc89f85068aff01c403a81e7042244fc275c7231b2d12066bf847d2015095e6c1847d201d079e391848103ce385c03a8e9e83cf118418b848100fe11442748d231c7201e40388e7f1b2e0e2c0f38e6f071220c42ca821f1d0a097412b44e9862e114403b806f00ea35246df803b03ce3d541c488310b2a06d47b644c7915640a2240c09b0902382410884a180f2384a240c09b00fe19dc108800b00f2141c68f8c5d1cd211f42fe88310eca131c73d409b80ea14a203fc4e90136008403f8e5b0e3e008403f8e5b0afe170c0378de280ff0084274853500ee01fa201c56f080501fe010807f09d2119a235c57909410ff62ca83fd0919118616a88a508c205dc275829c80ff12042748021168601fc391807508d501fe0f381b5062e1c8c8018d7b203a18e425e807500fd17463918ecc83cf004426b88d918ba12e40a981e7019223ec29e83ce8b8714440a985cf032e05dc04f81a688d73d7c2358ecc89031c8c01084e900de37da03fc1531ebd00fe240863f106600fc03f8ada8b83196c3bb43dd802219741ee4587898212fc6e5457f80ea3d022bdcff31fee3fd47f087451ad1157e0388d8c8ab301bc03a8db48a6f037c752453180e238b2293c2a30a65143e24082690a1d13a6274852900420844293452981320844005452780ea39c2274c02100ee01e404c8e2e89cb1c8c78642578cee095c32184a089c31c2423d84ca895315c422c44979afe402c76a847d0e9e1812241c47d0b9e0e1a238c0df1f4111b623e846c836300840d884e488cf1c8c80c443581f2110a1f1c3e30f6d106606f8fb4868f19dc013432580f2156a045c1fd01150c7e2a580568417237c2a940df8db6016c010820b063e390406f80770649037e01086db00b60c7c720871b0db6037c10543258db6016c1a3431f80421b6c02d820b063e0c947918079068f0084181801d0cf61bdc07443258db62434105431f8db6128c10542f187460c3c13c882506aa0c942d381e9055a2372105c02100b607ec04c8f2304221e220fdc05b0137008404d41cb804214420a8c05b028b1c8c7d1409b9f461c8c7c3405b80b60af404d84ab0c56243402d409b88a2016c181809b0969047e12885c50b7e051418f808081bf0d6413c409b80b619dc1ac8b7f21921cac245405b80b6037c7d4809b0132119a06fc2110137072c02dc05b0372016c04c820b0422002c3508211023e3dec04c842908a2026c8248d5308fa054433d81b304d607ec15d80df115507ee132867b1f4e1c242498a8d058a0bc420c415184223e9434d80e8823f0264108800b0b761a8204dc6af0015016e02d809b02a2026c02d80770a55026e02d809b1c7a3e2422885110b6902c61fd84a881371c8c02d84511f56392428884e880b7082c04d84f30162047c02d8f7500e6370c82488ad1a9a0b144b0804d1f15047e2798f8d097e10d482481da8163026c10581fb0b761c8c2798f830162355c1a3847d09fa120c4418485210a0b141238073115a013408f40b1a09202c21a3c07300f2373c2918f2c83f7026c10581fb20921c8c05841fb89e61c8c7d985011aad026e04d81fa80b719dc02d41fb88a2) (ReplayFast.packedGroup 6 0x119a11dc23b002e01cc04c80791b6908ee060801702bf1c8c0398df681830efc1998017854a030400b824d05aa0274141866306f2026401d82f300e237ec6fc8dfd0e12057c11d8d0e82bf11ec457815f078e36a419d830511761914011437981320bcc1afc0f105b60d1a16ac283049a030416a82a506bd0dce209829102310d7e15a8035053200241628723204e04e46bf42d5818209342a78283054a1c8c8148dff2056409c03787090c1a39fc438870b09fe0f1c6bf4283802e0304141809907e508ee004823a8507030400b900b0e46093606083bf1bca0934132c071013200ea126c3bf0182005c7f08de50cc6093415a82d500e200d414c829b0076002416282d7059a0e5c6b48131065e08d412e8283048a3fcc1b9883c849b153c1df801701823f8416a83bf1fea3fdc3858d6906be21c481f84ff0f8615cc02b82651fe5030600b80c1049a02741bc80730e460ad41528e03006a0a6400482c50272344a1bcc72300e637c2126c0c1049a0de403983bf1bd613cc1be847b1126115c25e811710f22c3438584a50e0e0f1c686437981820efc15a80f1022d09361df80170509027615a8379089e240404e4125865e1dac09240c1849a030403987231c0a026445b40c180e6093406082df8a9e0b7c25f8079076a13cc15288931b710b7e04c80770e4612fc7038d9709e61c2c21a40c1849a005c06080990e4637c2126c01700e60efc6f48de1109e0efc33182df0012093216fc117208e0936686858109e610fa00bc017006a111211dc8e7050208ec158824c84770b7c11d428185022062222c0170cc620242b5844d0a7e21ec27686570bf21cd43a38650887f42cc6f543339fd205260398de2808b092c32c82b30536003c022833280ff27ec2e6865111b61e5c03f81490a9910ae473800905320a6c56e844504750cce20983e7066501164978b2b0566003c1f383c504660114215436d887e0db20dac5c5036911060378e5888731c8c6fb44358b02344a217c1c31c490ca654c85ac846f003c11b4121865242dc1878749126a048459143f38ab600ea1dac3b500750e8e1d1829a87df13e447083e3874609e441283f287a70e8c0d543cd865208a21dfc371073623840ea88f502620aac474426584ca1fda1dac0731b79041e08380a6873b0d541ce420b9252082a106c00f041a10d4098439d873a0c420b3d0b3205d008e01181668767005c0b9438b8e4600846bd43758b16015a1b9c265007d015e02b855486df01347014333882a0f0c30541978cc60cca082c4d1020905fe0bf819686670ccc44e8919066d065e31d819686170c2c07043378ade0cdc39e435f9ad23fd437d8de482b30b3c0ac4351806e0acc2258659046627dc14c830d06e6245459f42f38a0e0dd401d42eb83d2056614e81590531058e167866f0f7e0bac37186fe8093198c024413982c61bc2024c23d002615bc179833706a2118c09c804920f50d763618e5e86b31ad473d43518ade0bcc19b873b0d1a19420adc15b0a62363a11bc20d046d093626a824c868f16a42a3862285ff0bfc14842eb859e1c1216fc03905310b564118e5c851319bc132847f05121f9215cd047076109a668982651c050566155839f026101060ac8040836300440d8425b88260b7a054c65d015104b6214812c84b3016c2384255801a10ba00fc215003d08262dd805080ff17cc39f402b80fe0954028821100560264104425580fe0084720805b1c92014412a807f1c9211bc03f890d04110956237823f860628dc00e41bf872e251a0dec66f0f7a23fa0dac5130975026e47b846880ff026c03f81b5060604a403a8350836b01fc255802100a212d203fc07f00a2053c01080770039065e2b1813482ef12cc02d4163a10a02ca028c0510d2219dc02883590622058c1f7893116fd058e31e805082671a0424640c992aa17ea05ec6150401014600f80510882007c0288e3d025216d2028c051003e14ac00f8051017a06e472140bd803e0144108852a80ff01dc2c9405180fe007c04d805080ff01fc00f805b05aa026c339829d071a04a41d581b50816103454c8924816721dc3a0405180ee168a020c13300a1007e064816300fe01040598e59032e397400f80bd168611840bb8d8d1cc6398426082a3022609c472f40bd817a39720cbc01f08c2072c7158af30abd058e02080c902c6065c5a187231cfe01cc6cb419980f239fa0cbc041003e2bcc094816301921c8c71c80711b2d058e04c8211068e010400f8162830f0a8c30941778572205433b835d003e09640de825a82b701d435f40c9819201040ad8b431045056e0648041003e01fc22884610a2201d40378b431b6103263918041019205dc03b806f02b505de04c83b281931c8c020801f00fe1144230851100ea01bc1088b431b7d02f603c8e2a81671e54020405189ce0aec4f286d48083032403f80b3017a34640208197030e211472c846d12be3984028887720f20e340bb8919053e08843db8313042e397a0cbc041095601fc05980bd08a22c3c0c388451cb2115c43c905300a20ed20c3c0410166119408b4041816602f472e80c900fe02cc05e8d190b9e02244228e59008221c481f88cd0aa902f61758077016601fc06480bd025235a40948177036a0a7c12a8ff2817b061c059807f019211440cb819902523f84593847d017a))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc02c8d5909fa1604039887d097a12fc6e888431f7e0aec45682c50dce1c1c1714059806601647db409380e6374202cc03300823eec7e08fb9012601347de8113097a130403b8dd100b2392a049c0331f8201047dd8fb91f7e12fc089814f1f79010603080330082032c6e8812900e23cba020c14f00663edc7df8fc11f7a1c247dc847b030e374410a81291e5e01d4725822f209210446ac826b036610845464033804200cc049804104223f4a019c041012600cc0a18fcb0dbe01347e28fcf08f6085404c800b00ea39441018ea7062e1e9c1d088ab033e2072019c0930082050c7e58fd100661fa47e781911d4e05743a88d5c82bb11fc3bc4033829e3f147e88fcb042a3f3c23d815d1d4e0c5c3208dd70132002c03a8e5102f23bcc51381c30aae00ca0bccfc51f963f3c23d8fd10c82375c75383fd209235720aec2150132002c03a8e510c3a35742b8860882870844049c0410ec6024c09480cb0e4604fe79e80f780e2377a064c40f0ade1d1c43a40938f92010404980610ec5024e0208093090e1d8c3918fdb027e3cf423d80751cae03dc75483170c82377c82480c91ac503de207815d0ae61822049c1290ec5010602084ab042a114a020c2a701ee050c04987c90cba13cc3918ef5009a189c7ec8ea909ee358c020816b80e6377a049c7c90956085427987231f9201347ec847b022601cc04984bd00f2377c2ab800b0576154c32d827d0daa0c04554414381ee050c3e484f30e463bd403b81911cae3aa40b58fd909ee12b46b1416b8ad619840b8414381ee121c3e484f30e463f6c25f81131fb219a43b38273207e40e422b857308ea1e6c3ad824307ea259a07bc0f7054d04fe0a78fd881ef03dc0a187c909e61c8c7e4804d144e08ac7ec40f792d6050c3918fcd1f9212fc1ba81131fb103468478362819722b409f84dd01a2225c2f78aa907fe03dc065415d8c3a358a05fc0bf1c5201bc6d740bf80e21a2a013c02721660dc41c9866f001222ac0a788f1037a0b3c05f87010a0605363f9856103b904e61b88393080e19bc48980e10a061c52013c1390cde24340048027024a1c9209cc5df024a0024337890d004e42cc32a83250ef61a8a092c8f1077104660048418821705ac70841038932005a02ec26108fa1fbc02e882b0aae40fc332409b8b9e071c0ae809a81ff071c006861d0932100a07cc82d01f20684207800706c903ee23580568187030c07d8887034d03e635e832b028215bc85885f5027502be195810b015d03b6130847d121210cc2ab85510ae60f843e1833b10f216dc18640d58cb60024859805a819b01dc805409d8cd20ef204ac27d01aa07cc2e482e7003605bc07f83f880ff15bc195894b034218743c983830e7501a6489913f0b9e0e7433e81c70aaa1e8447b8131034e15e407c80cd019e07c40a64049811a00242ef8258802f289c2c5851d03ee24840f988848013125400b8009047a00d61df8663056a10ac14d88ab042204a42ce841508260f9c3d6811916461a3414840098b1e01fc01a8009002e01a4391812900e23d7a01ac009002e053c1df8129006a01c421d4035802e04a400483bf013a012401a8009098a0252024c017025200241df8049013b01c41ad404980d200d400b86632166002439181290092053c1df823d0e1201bc04a847b099601c414f8e390856093204ac01702520efc03880ee809301c47b9400980d210e400b814f0cc642cc01a8069077e08f40948009013a0a7c215824d0059002600b8663216600d403484bd096e13c404a8723002e053c0248e031c0a37c423d8709069229a46cb800904d1027633190b3029e02543918e031c0a13846f840958e46381a034c663012a053c034807f802e198c01a807e80d30efc01a80691bc602740378e5a813b0efc6f18017013a01c47a04069877e00d42a7801700d2092407685cf077e08f4016829f0c52110423d813881db379c6f48deb1bc2040c6c6409d813a0a6414d82d7059a0e5c098832f0ed62c8c5928796813b198c158812505d501a61df854f006a005c024823d013a03b4004c663001210ac14088e70036412c158817903d204c4132829d07da09fc0c180dd06d601a428a8841044503b6094824d053e01c479f86a901da3d1213fc4b7097216fc2d242658ed2158439a424d853215141668372827301c479f80ed9e8e166c309409d877e005c6f38de91bd6378423d87090c4a22ec1e3870b1a1900d60308017854a005c01a8049077e3abc13f823d027203b404e4139802e00d402483bf04c902763918ed4806b00d40e2827e806b00d4042827e806b0a94024827f0506027412680170ba2012400b824d04fe0a0c04e803500120ad414c82c50e463b6c76181391a5d00d601a827e850717b413fc495077e012400b827f04cb3abc6d0872304ca3b5213fc4950042005c0248283088a005c13f804900e6367a13fc073009209fc00b82df1b390a0e0398da284ff1254126c01700920efc0398d9a832712cc80940178042005a076c19301d906360c687fe84770c641e341b1848609744b2418d8b0606c2076c6630f4e063407682c104761b4c19782fe8327198c32887a707420b0427186d30ac21bac0c988a08477198c3d380ed0582138c369827f084503067378e891d0e348c2798500802f125400b823b1be60994060823b002e) (ReplayFast.packedGroup 6 0x3fc028800d000601a43e580ff038e09542078157080642c402180a301ca12f4113818511e60dec02580210486028415d886706260a7c57c82ad006216c42b9802b037e04c41ea839f083e058c45881d7015e04545878221105620c481f905708b612c47f44115881e15cc0c8807b0222057408a8077037a39b40f18e82837b1c8c27981bd1d0a0a040ee411583aa045473481e31cf5075681281e320110456163811509f600f44da8ac9067a097c1bf415d804214d403b815d202e0b1c1db40af855200ea034c0af00d2026a0d5c0770075069603c803a814302840218af2828701e43eb413383aa094411782f504b604c407dc2ad044502a6193835080c700141d18299053627dc15f83930ec20b8201dc03b1f76018c7bd84890349018e031803b05aa3eea031c0211f96018c07d8fc480c700ec7dd890d00763eec160806303e602a47e8403b826600ec04c876282670c0c0388dd702663f1415e8f7b0356050a15ec071092a375a099c1f30ad60f747e840fb9aba050c127879301f63a9c7798133146e3f3a0d5c1ab1f7608542948762828700847e58d5d08523eec391814300763f5403a811d003e053c259835e81f700847e58429049e1e4c7538ef305aa357423e81331f9e0af407d825d158a015c3f3857305d903ee01080fa826704cc05940639bae243403142d5921a00ec0d5c07500e206aa160c1f30c4e3f42127c0af01f106ae0d58dd683e7093c41d81f30d5a3dec0108fcb0cc215ac3ff87510ae6357403e81711f9d093e12781f38582198412582bd216607ca160cdd70c06018a0d5d049023906966eb8071007602647ea8723079a3eea05ec1ab017a0692154c07702390a9e00f82a580b63de2150c07502390a0638482691d0d08d61378b570469085e10b83e9072a0e9c150427384c212fc23e84310c8e21c41829070818342cc0604083810601e4139408380e2051c0418051023a00ac1408d8d008e39642f4842c8503020c028811d005609fe13480610e4639bc0a785e91d0909ce0a382690b11051e0a7814683bf1ffc030857303160c4c2ff821f067620ac13c903f101609020c5c2290d2a0c3a0a3c125023a00240158107028e1d4421b4147820e1d44092811d004203ac083802f04e6317403082f2820f041c092811c820f09a4010823d001200ac0a38e73031638bc0ef807900e20cec73880271b22231c08383fb0b820c4c327874912321cda0c5c00900560084739826304e5051e004802b028e39ac1318273031609442e2837107360e4c0a380eb11e20534098815b0502001413f4147921a0a941b8839b028d02de05b8282854b24340c541df861a0c4c188800900560084416832104f20e6c2d382a501d624cc153821f105640ec12282c50532276c0ef82ad05f60bcc0ad806b028e11d46c886411ce90a9e004802b0042098c7398e6b028e062a152c0eb0503008411e8009005610dc01782830502000c19d8019061a0c443c3831306420e6c10f813110560ab41544283a27e03e2140c009005610dc01085ff06260c3c1cd8247107a18fc1408e671ce6347471089031c210a06004802b086e09cc0c581471c1e39ac68d84911c3d062e004800b00f2062a139c009005609e428c8228831700240158e7b0ef639a2083c18b00c2041a0c5c125023a002401584ab004238bc038802711e20dc41c9865104a2101c6c881311296171415683db029a0a642a484d1014d041e3288655129609442df85c506e20e4c20383d7028e056c478814d026213441568106828f0dc41c982510b8a049408e8009005603b43bd8d211c660bdc00288f105010496493805081070024041811d824a0084141802f023a393462e8d8b00c201cc728411d823a09cc72a411d824a345c0108e4f0506386c1348e57029e394c05987230d061a3c72582a50ae6154420786110aae382c19d816d0efe051c08e8313031608a471442a580ce18246c5848900550a0e1348e5701d61432092c14f0ea239341348e570042393c729847b0e46392c1c3890d11e202fc23c8005024a39441fd83710b8a0e6c140c14d026209fe156810484e709a472b804d0e46392c48680bf08f21704728426984d2020c028426984ce084426642678012023401540df80560ec406f424d85a60a62124c29d13b61ac20cdc295096e12ec363819a846f1f5443c422b89de044a0f0c00f0cc61f64133823683ab0e4c191830e839300846fb418f84de0cbc11a408784a217140ea80870c86254c0c7854300d603ac09c83ae810f094404382f503aa167c113806a82f704a40b4c0751ebd054e2dc85cf02a6140c23481c909dd042600d836d05b6078428b81b502d2036450a808102120d2c0bd4223853203cc14d41f79f7e0a8c6e840df81be3e020f6c1ed0732130a0f9c01f1ef507a60ce805083b30234004805b005603c416d81e90b52151c1a3871303b107a6046800900b600ac07882db21661b042d441b9801206e20eec26314d1073e03b81ce837b385c0c88e6e833f35d40c88d2e8303098c0c0418780123e4c0469002830309846bc417980123e7c046901c82bb35dc0e18f0882873f142368fd4822712e459884b6806713440c081f105ea23da00fc0330b76007a049c06f1ba100ce010803280b301d47974033806601047dd805908ca024a02cc0331f823ee40208fbb09e6)) (q (ReplayFast.packedGroup 6 0x104003840f029e15cc02a87231f6d01563918dd11f7e019c7de4041801a03e2003c069000e01041d8811d001a00840378dd48083003407c8069006a084400680470042010439181f7032e0a92020c007001a00540348211008e008401a87231ba23efc7dc8fb71ab23f042628389029e231457a8fbc800f0034108803500d2187404f8041000e02940164007806a001c02a40a5842200d4034861d00820fec48c800d013e046424f4041801a187401a809f0082001c108808712a603842818541216619bc331870108360b3c1f380a9053608c405240a9878a02962b7813a813f205c30e8015039602a40a94041902e187400a80210c76190c319812b02a608aa019c2ad020a0bd41284013836a07c44a9400d80d20844009800d0c3a00ac0108251061600cc070811f0b8a0fec16484b70a720ab404f80b70081027e1288329013e0a2c17c817d0702152c3ac409f81d219a41c7400d808644fc0108069014a0ab415b800d096e031c04f802f0b16289c09180c502ca2a641a940c5897217140fc8880813f003407380e0801b01a4052800d013e03148258402818b01a426d84d1227e0084017871905ea0bba052c00d008644fc1088021053227dc06281cd014a151426884db04a20bd40998719005d031606283ad0dad047e006803301c212dc29e80a4815318c431a85cb119d00d6034812f0252196c05480351e5e047c05f4035804200d409a84b3003d04d6034811f054104be034821101ef1c8c02340918ac21cec2d08550806b00d4034802b054a03c428b819b122100d601a8069a192198c104404780223f240488069008e04fc6ef4015802a15dc851856d0252171409a822709a6112425b4047808e02460108fcc808f011c7e4812f1ac6120c0978d631e7a03dc048811c81ef04bc6b180471f9211f422880f7076208bc020807f04a20dc475482f507b6167c113815705ce3bd20abc13d02da291c18340f781ee3e0a097d049023a01d4097413f80e204be0948f3c81ef04a479e8663049603da009c043002502d605a84b680cb0aac032412b800e05fa082c005020904663318336822b002400540ff927a07a2048c1ab00423f340088fc900ea120c79e4069812201a46ef4091892a3e0c048801f007602447e1807900ee3cf408e804320920b6c0788ea91ac622b414f831708fa1a947ed40918076243404840e580ee0bc408e40d187c613e2067c4ab0016092c0a140bd9e8a01c46f340af8022356a032c67700c902a6456881b112e1bcc065409b80e2374204bc8d703d9020e04684e480fb0ac41464065856204ba030c23b09210156213856f02820cac0ba813a808b020c71640138026011415980a90a8900a60148025035a02f41008631035d004603280110ee619842b582e500420184859805508ca154c13e85c90ea215441d985730af209640b7808900fa22ac26f8747003e14942b2873b08ea147c0f28313053e08dc22c8181043220ac81d8245058a036439188231cb501f62b5866100221dcc02a80890042064485983b304b215443a8827d08ca01845138065012e20bc39a873d067224143a3862f081210541e08293017a0a5c0db82c500f9025e2b5866100221dcc02a80890042064485983b304b2154c2328061144e01943e989190f1610241e880bd052e0b14169807d803e1c8c010801100ca1d441d98259012e01f44618245084235aa03ec75100ca20f403e8d6d01a235a203ec83520d620f401083b304b201942b585510ae619843f7807d0eba03447fe40978302091441a872320d6359c7f686891bc50226026817080ab018402a406580c2243402ac14f0ad6154c2a8860f0ea200443b98021048217542c28936809301e4392401180ca012402a801100760224023813e8023012402a8173002205aa048c0791e79015602487510122015403b826881230d34032803a80ab024404d856b0cc2004422688090a7e214c108886705ca064401090b3015e025c253805504ca16ac3d4873b065e083204bc56b0cc2004422688090a7e063202ac40d081614fc25382910c6601542908096815f200c0f0409b8ad619841088867001643240d240918ad6219c17290bb0aa2113c2e380910256147c04d40918cc242ec2e382110ad6219c22786df05ca111c048845f0137289c1b3404980420124004802101363e8c03080af1fe21d440c584651af60c4c0e4826101ca0cec06740e584f21a9a067c0090bfe3e8a057c02101360644766856b0142053c0bc40a1804200247d1867f144e3c3204dc0a100c2026c3a88d7e8147409c76a867f1ff1028604d875108ca01cc689409b8142119404d40a1829e098401880090cc215ac05187ff0ae6077c05040a384c200c4330856b032210a451380a3062e1f8c19d83451e3202bc23f8883117a115c1e388fd0dc20a2478d40a39db63a3c23f8345141a1f34300409b8ad6198404d8883001204642a885730fca217c7d840a19ade3ffc03e8f908137026c0a780a1032215ac513809b0ea21a0421480cf015e028c75b40cf9c063db40398089204d02be00480af033e355c33f8d36815f421483c80090b7a0d1474787651de1028e2b58a27014235bc78186f51ffd0286004806106c1026e038807900c237fa034c0730075012e16d88ea8087071c00680030086173c04d81a7019e12ea021c56f0f96) (q (ReplayFast.packedGroup 6 0xa616685a5122d009601282510b9e004c0078d2d1d623a6c47883710f260e6c1c980fd0af9009600080090a6e02340078723003f053c76d401d8b4a006c05540138002004400485370042003c04680131db63b34761847d0caa00741c340138042003c0098ec7091e03a2009c011001e004c75e85d701d1004e3918001001214dc007808d08fa0e1c0098eb10caa007618f8088802703b4000400f8002002429b8263001e17fc189808d048e421400e80130452227c14f8021003e3a5c47880750446051a00fc3130002023400e8013045219ec05980111d2a23c41118075020d003e00080090a6e098c007821f20f2007c01080111d9602cc760401f8002002429b800f000e0b1c0468263043e41e400e801306760c441cd878704f20c3441584ff058a00840a3801f0b4e0044190879313b63ae407e8ec90dfa34a200fc001001214dc046833b04c6003c10f9079105600740098007058e051c188839b0f0e09e418684ff058a02cc2d381df0642276c75f87930e1203f41e38d26803b1c8c00880211d8602cc76640138042004475680b31d55003e19d8001001214dc1898305061a3ad401080111d5a3aac13d85e91d5d001e1319089118500060098001000e014401084a3003e0962003c013000e00740078591092a0bca007c01d0026235c09b80250566003c01b8c07080a0f640718028804b004c019801d11ae001c1798c07004a0894126402585a600940e08abb026100ce019801d0026001c2058413063a2b641d5805f05e500ce00e8013000e025c205826f0066232c09b82f3004a09341698253069e187c08786350a7a022a019c01304de104c00e88d7000e164409b82f30566003c2028233065a00a60868442803b198c009801d012e004c4c1841308160ea459584250052019200ec013006600740f082d10f81007601a80130066093446b8007008200ec39183ef0039010603980771b2e049439183c8806b004c01980350c9e063c30d4035802600cc01a8663046900d60098033049a235c003892f006a0b4409888e1003a0104391803a808301cc03b84ea806b01f43e081308067004c019802500c900ce00982b311ae0ac4003803500760344019403b839e39fa01ac07300ee04946cb80338e46007641181171cb90006009800708c203fc0ce838d03d2000417987d902b1004e0108013000e00ec00e8fb900f224347994013802200d401880330026001c01d80410c9e19543318fc71eee0cd423f8047053e08741ef882b09e213d427f811d0d0a0b6c3da4047800e00ec07882a8808342cc0094035800e00ec1548033015e001c01d84ad006641240398dd28067011c01a801300820474078829f000e00ec0398055097e0164009840f009e00ca02ac47d086221c481f84a8808f053c020811d006a187400982db01e2001c02a804704060d1a02ac723049e356201ac14f00820474003803b00aa13c401a80671abe41240398dd880cf004c020811d01e20a7c16d8007007611f40398dd905763f5c25f84cb0e0e23aa01ac041023a004c078829f000e00ec0398035006202cc83c87b700f2019c15981430132243410740678d3a14a4486831a806b001c01d8041023a004c16d80f1053e11ec0398911078600d423b88730a5a019c0f782b320920aec6928d4b1ac222d435d86b9062e1e643838d590e020e6c327837680cf244407883c305b6342c3859047003603640298597216500d607880070076130401a82bb01ea42ca02ac041023a004c078829f000e00ec039807900aa224c059907900b208543db8529001600d4023890d05761c8c6e84059800e00ec25f80591b820ad4096405985660aec7bf4055800e00ec6ec90490576357c2808fd68083001c0d5403388ba42ca009c033003a004c7e0401d803a026407b4033803a02640238723006500d625f812d20923582019c033000e00ec03b811d00e613cc00e8021006a0a941e6870b1ba235640e2847d0b023efc2578368806b0074486801e8067001c01d8077023a01cc00e80111f6e0bc46e9401d806600743318007019e00ea019c007034a002a00ec0070349004e003803b00f23cec03980e51bb900361d882b920920422003c069000e0034094825106e20e4c2e2839b0f2605344788643026203f401980be801b01a4010800d054e004c859812900d20844023814f06ae0474391805880270034003803504a20dc400a84070f1607bc00985610b4e248a00ac08702120ae2006c007023601a4003870b023a198c12580690422011c3918092800f003424a800d00d200d400a801d000e0474117801f04a20dc417a878b073615842a885a10e72169c19080fa800f007400a800d000e01a401080ad03960fec033804100ea3ccc7498d3b1e763cc40f384fb10f201543f38edf01d2124479b404180ea001c006801d015a072c03483fb00ce00847998f3b1e6213ec02a804080cf15dc46c84d718ba074406340559a76008479983bb099101060348d3b000e3a4c0108f33002a3b7c27b86551e6d0076136800c802b01a406f400d801a01a41088047004200d4255801104a2173c7988daf1e7234ec26287231e5e053c00a8f370a4e007200ad09d04220482006c06900ea047410880470e46026c12885c503120dc41cd8793029a23c40fe850501e602d2003c0690422011c01a800d002a) (ReplayFast.packedGroup 6 0x1a414e82c500ca0004004802b042200dc036c0210bca011a033c001001200ac10880210bca011c033406b8042019a034c001001208441e1826d093d00de03286db006e01d41f24067829e3faa032c00104220024078891105b60db428b83b10786066c82d849e80c700040048f87001a3e7201bc021028e396a019c04300150096824800104ce009401980371c2d00ce00080090086002c824800104ce01d40cc4025a0920004004802b04ce00940198e6e806f41240008267006601dc76a4033a0920004004802b04ce0334012c033004a0234010803702f6406201bc0370386023402a805f829e3c6201bc021006600940468111042a017c01b8027216619540514037885240ac163807509f6002c01b83a5000d00de815902903d6409c3348655205601b401b83451ff1017e088805984da0012019d049011a070c0a38e251cca19fc0ca4025a092023410a84ab00ee051c7328079004a002c21781c304260d143f1825d0486218c24e86b6800f001c010803300b2017c7f78055029e3ff202fc001011a1c8c810814f00aa40ba02cc0330002001c04690130e463f9a019c021001e001c0028033008a01647f4805f029e018c03982dc80c700047f58263011a00c4147841d002e18fc5628ef880b3001c0228033000a016402280070066008402f8045000e0004039800f09e60b2c13d8033029e1b0a02fc001000a017c72e8e5b04f610b202fc0771fd2016602a814f1fe50156174800080a3379c77e81c31ad501160198021000e00140078fe1008a01dc72c40459fc20a14000808d00f64124116801704c20a3c77b863f158a053c20e40338042003c00380050002023439180332032402c0a782e9204d00ce391808d001200cc0a7807700f201cc8078e6f001637c433f85231e0d00ce391808d0066011402384f30596013e0a78d82808f1c8c0a7901c808b1c8c18b808d04f6028421e838a80671c8c0a7808d00ee01cc0128df704f6380a012c08d209210bc33f8e84800f0004004802104b1001600281a9000a0214000823d000a032c004865b009a001c14d829d055e0b842058a9907e20fdc145825100221714048814d09b212dc29e80250a7200ca003c0050cb6001c0e9864311b6133c0ff84b70a7a14e429d86d5055e00140268001047a0fec06582110012072c00883ab08162a641458033004b162c5138b3b123e0592003c007004900ce0008009047a060c0358002804b00140128001047a0fec45183710cb623c40a68249099e0a5436a4025804a133c36c4025800208f408989e50d8e1c5c14c829b07360b82001c019005e000a003c085000b00840028007004a0dc41cd839304a21714478814d005204c2012c90d000d00160038005004a39dc48680751eb90096003814700ea001c486800100120964002823d1c5e3d6c163814f00223d647a585e50926156414f80631a81001e0028007004200941088723039605a473c4025800a001c011c0211fda3fbc72d814f1fd6000416380090056084411e86e90bca13c414f85b90059001e00280010422003c00481fb04ea0004108814f000e00c4130828f0c8a009418b87e30e460cec1a280231e1900960008fed1fd63fbc2ee88bd0b32004420b4007829e00040038fed1ace3fac7f782dd095a098c0a58fde800f00040a7821107161c8c0089049203a408480f8187040a37da002c129004a0044000800900b60844002834101de01c412880750b8a01140a6822f1be21c8c6f040058252009400780010012016c1088005062e1c8c019803500822aec1628007029e10ec0388e02806b08bc0e94033829e0004004805b001e0c5c108823d005a0a7c110882b207609fc03a83430e1a10ea002c129004a0044000800900b6114401a865504a2228c023803b006605342688004808f0844023804e806b04a401280110002002402d82110ca200d401d8047029e013e21d80710d85011e00082110bd203bc038822c808300041088009093e151201dc0010422002411e80b0806b0004004805b08a219a412885c5029a13441178033000b0f3c0028d650bd235aa012c90d004900ce000823d04ee204c59984b6804b0dc41c9839b004a000411e88f102620ab414c82230a920dc41c9839b11e204c41568251041617141f580a6804b0044000800900b624341b8839b0726228c0a788f10f2605340988029028e01d448688a306e20e4c1cd8131005200040ad877b004a36e2014c64304a216fc0808028804b0dc41c9839b121a00043bd83411a8a03f40378146803f0e4c1b84013853e0cec162809d052d003e0078001001214dc046801f001e004c0a78ed8802700940098021001e00040048537006600d47638ec5009a3b2413882a31b3e01dc0854035801e00d401d87231d6100ee0008025001214dc0198035007613cc046865500ae01340b885730aae1c8c336839080771c8c7574035804a004c0078001001214dc04680351d9e1a64695805706ea19a4026876711e205c42c18579091624cc2b3816f06aa0b640988393017100de3b3817100ae0c7c2458573070e0cec23a81b0806b00040048025121a18aa019c025002600440078001001214dc0468ebd1a4e175c75d808900ae19a402687670ac2159c18f858300f205bc005872309363aac12181bb042e122c1e9839d079616ba012c14f0049)))) (q (q (ReplayFast.packedGroup 6 0x378c06488ad066200e2009c029004200447ef801f000200340098fe3005e103c30e85731aca21643f2402f801a0004008802900263f8c131801f000601cc755813d001208f40108de1045a4124016c16d083a00ae13581b308e5004e014802100223f7c000800d011a007c001865510be3f9c02b84f30ae601cc81c822d10f2220c130906b210a0874122801312c900a60088001001a02340018723068a00a40159011005a053c80740259be200946ba402d868a023425580090cfe227c76182a300f200cc6f8402b80020034046804d1156064c2598045201e058406440298e4600440018073005200ac32a885f0caa0004006808d000612ac010804d0112015c80f8e050aae15cc012833f1b0900ae000800300e60d14391801100560004006808d000612ac01f8e0308ba40b401288ad02ce095c16284f3090900ae0008345001a0234010901d203e19fc46388ab1d9a0c4c06440298002000c03987230022003404684ab0012008403c800b029e008c80e8df70cfe010c7664023800200340468003095600fc1398e03004a360a00fc0110006007c03b8723000200340468003095600847378e7900e600fc6cb8e85004a013432a80c0803f0044000800d011a000c2558021003e396c72c8023040e00a472f8655011242cc2ab8057161e15cc1c840298042396c013c0550019008e0108e5b001a000c000804d0966397c13d8e62803f01dc001401d80ce002a00dc55d03ea2522006c01b000a0004004800d00223e12006c01b001a000400481d90e4600447cd401b80020024006805b09660004004802b001a001400d9049003a35340ec8574803b003400280030002002400e84bf1f1a0764200401d803a0004004802b001a016c488847d070e0f6c00d82db000612ac2c0843109e221c481f87c30ae601e42a881150bd6068c06e80db0ac2030a00dc0010012003402d802b003a10a416d8abb01e2244400182c30b0e0bec00d8019003e412c23e8581070e13c452380da80370004004802b001a000c2c3805b01e20b6c55d82c305f6006c06c84f1112600140ed8001001200ac02d80f103b21c8c1438fb0803f0004004800300e6342200ec001001200ac006805b05b62aec07880030c3a007400f81d900460b0c2c382fd009613c42c085748047000400481770019007e0008009003a00140ed8002803b0004004800309560056021862a801b00140008009000600847c381b90289001648680010006002428d4003800200240118027000600ac02d800d00c9000e01382510b8a04a4108814f029a00541b8801f11e20e6c098802901d6000c002814101f2170448c4003802204e41368002802b009c0a78011025200b40008023002a09b4259804115760b1400e8055017900767f18de10f663f9200ac02704a217140a6814f002216fc094802d00460084002840f0ae6162c0008015051e10743fd40158c86000400a82630bd235947f3801d007a396200ac6431e8a35ac03a801d1cbd000e0008009000a003411e8021002a000a016c02702521c8c017802d060608440088e6f00ea03ba017c02706060194002861d00020644016821100461c8c6ba840f029e0a3c2b98637201d00b601680230002009c2f4830304221c8c01a8065029e00bc70140358002009c1088023068217a4391804f04a2173c0168303000a187401d836f029e00be0378e84805b009c02c840f0ae615bc01382510b9e008c00085e90606084411e8035144e0c2c065802d0e46017c14f8345100202ec12e80d71d09009e0a78023005e009c01b803f0002023411c403f800202cc83c90850c5a0c144594037805e009c000808d002216ca013c027005e008c008814f1fc201547f9402f804600bc06a8000805f008c000800900b6009c0008009005603c416d8f890e46053c1a38faa804f008c0008009047a0084013823f00b5009e008824f0002008c0138ebb0ef6053c7674027800200241b088f10f26004401180010042009c0388075028e02040a7802f006e1ad40769004806f1dec8048f051ae2401c3848060805f01d40a38071006241241ac877b0649008e017802100020024011890d00160124010802f006e3b1400080091f3a008c01f8d77051e18fc0088793029e4004784848d202900fe01780010012008c486800b209201d40a34037805e093c011402f8046084412883710b7e0e4c01781a1105a050407c8283044e05541848b24805f00840008023000a009c011800106060024010802b00c601fc00240238042008c7f4800100123e7404684668047000411e8021006e008c065802f1bc6008403881291e8100be0948001042200140c8823d0046032c0178021007e1c8c6bd861d102e00b414f8046805f00041088009004200ba011c001042200240108023005f05447c3402380020014108823d004601a41fd81cb0a8a00ec14f913f005e205c023c001042200842728345113e011a017c069000208f4010802f062a0012034c005042218740348191071600fe000802104c20a3c39180471bee00fc0c34023800a06440108fed1fbe008c30e8d6700d2378c287806a80d308bc0704037825200da033c0431bc500de259803704da0a64162800100120194015802100d23fb46f182a300cd01a60328299058a0004004802b042200840368723203e0a8c6fb4037853e) (ReplayFast.packedGroup 4 0xb2c0398d332092369a012c003004a01cc0008009000612ac00a800b0022148c6f040258002000c01084f300260034046827b059601cc1ba80508043009c0128001001a023401085d1004a0004006808d000612ac004802100e601e400580430871009e0128013001a0004010808302220094000800d011a000c010802700ee14d4000800d011a000c2558016804f070c006802500020234001802102bd009600980030042053c0128ef9004e070c0a44027829e00940108001001a023401380131df2000c25580170435009e0a780250042004c18a8ef8804b000400184ab0012009400a800a804b08a413c831306761e4c0068013000200844638f0a803b0004006808d000612ac01240138002000c00984ab00120d8400ac0790005004e000800d011a004c32a80150ade022200ac0130caa217c00880068027004c014801f0022000409e800d0006002411e8021002a007413180271d5a01cc16e80310059007600a80130052007c0568011000204f40068003001208f40108feb1d6201cc1ae803104c211f40b6802a802b00a400184ab0002002400a807300f200cc6f34015881e15cc0098029000612ac0008009004201cc0178015097e142403c801c802b000c2558001001200546f4402f8006004c010801f005201cc00688ab00aa)) (q (ReplayFast.packedGroup 3 0x4c000808d007e053c1c2400b8042004c000800d0006002c00a800f0322187400d8f011dee34cc85884f304f611f42d883691dfa013477f401b8016005418a800e802b002c0008021001a023400480f105b6244414f8abb002a412c00d80d30a16049c0478053021e013440b84ad1d620154755401580160084009800d00023a2c008861d1dee0174699400b8042004c006800b0022053c77b80551df9002e0008009000612ac00a800b004a0b6c078904b0aba1f74285808f012a043a012c003004a009c0398dea804f00940098f010002002400184ab002a148c0054025802200040108013001a000c27980251dee) (q (ReplayFast.packedGroup 2 0xc25580070386040a003c011001e289c006800b004200fc214904b0012205c009845d2166001a009c00300e610a40108723029e008a004c429000200242b780188023003c005831500020034046800309561c8c008801700e600c400e400f8016003c0098001001a023439180111e0d003e006800b0042) (ReplayFast.packedGroup 0 0x5003e003c000800d011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36142 : (runProg 6 (evenMask 217) (s36142,get4 s36142 0) p36142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h73 h85 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36142 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7733,(R u65 Z19 65)⟩,⟨Z775,Z5196,Z775,Z775⟩,⟨(R u32 Z1632 32),Z6146,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z7022,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u5 Z256 5),Z3649,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1029,Z5370,Z1029,Z1029⟩,⟨Z1834,Z6362,Z1834,Z1834⟩,⟨Z2647,Z7158,Z2647,Z2647⟩⟩,⟨⟨Z389,Z3881,Z389,Z389⟩,⟨(R u96 Z1247 96),Z5716,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z6676,Z2004,Z2004⟩,⟨(R Z2836 u117 117),Z7349,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z613,Z5053,Z613,Z613⟩,⟨(R u96 Z1457 96),Z5954,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2226 105),Z6869,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u57 Z3117 57),Z7497,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7793,(R u65 Z118 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5247,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z6202,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z7059,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3724,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1112,Z5413,Z1112,Z1112⟩,⟨Z1866,Z6414,Z1866,Z1866⟩,⟨Z2675,Z7202,Z2675,Z2675⟩⟩,⟨⟨Z497,Z4789,Z497,Z497⟩,⟨(R u122 Z1337 122),Z5752,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2024,Z6742,Z2024,Z2024⟩,⟨Z2892,Z7401,Z2892,Z2892⟩⟩,⟨⟨Z654,Z5070,Z654,Z654⟩,⟨(R u85 Z1507 85),Z6000,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z6909,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3181 u58 58),Z7535,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3509,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z957 u3 3) u17 17),Z5280,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1754,Z6264,Z1754,Z1754⟩,⟨(R u112 Z2480 112),Z7086,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3811,Z320,Z320⟩,⟨Z1140,Z5558,Z1140,Z1140⟩,⟨Z1931,Z6512,Z1931,Z1931⟩,⟨Z2773,Z7253,Z2773,Z2773⟩⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨Z1371,Z5791,Z1371,Z1371⟩,⟨(R u112 Z2070 112),Z6784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3030 123),Z7435,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z694,Z5122,Z694,Z694⟩,⟨(R u96 Z1546 96),Z6048,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2327 105),Z6946,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3261,Z7584,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z187,Z3614,Z187,Z187⟩,⟨Z992,Z5330,Z992,Z992⟩,⟨Z1798,Z6312,Z1798,Z1798⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7123,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z354,Z3859,Z354,Z354⟩,⟨Z1199,Z5666,Z1199,Z1199⟩,⟨Z1963,Z6580,Z1963,Z1963⟩,⟨Z2797,Z7297,Z2797,Z2797⟩⟩,⟨⟨(R Z559 u73 73),Z4940,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1407,Z5859,Z1407,Z1407⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6813,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7462,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z739,Z5152,Z739,Z739⟩,⟨(R u32 Z1578 32),Z6104,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6982,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7689,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3427,Z7744,(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5203,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z6156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7038,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z263,Z3661,Z263,Z263⟩,⟨Z1036,Z5376,Z1036,Z1036⟩,⟨Z1846,Z6372,Z1846,Z1846⟩,⟨Z2659,Z7169,Z2659,Z2659⟩⟩,⟨⟨Z398,Z4741,Z398,Z398⟩,⟨Z1281,Z5727,Z1281,Z1281⟩,⟨Z2010,Z6717,Z2010,Z2010⟩,⟨Z2841,Z7362,Z2841,Z2841⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨(R u105 Z2230 105),Z6887,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3135,Z7514,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7811,(R u65 Z128 65)⟩,⟨Z923,Z5260,Z923,Z923⟩,⟨Z1712,Z6220,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z7069,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3758,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1121,Z5453,Z1121,Z1121⟩,⟨Z1870,Z6426,Z1870,Z1870⟩,⟨Z2679,Z7226,Z2679,Z2679⟩⟩,⟨⟨Z501,Z4816,Z501,Z501⟩,⟨(R u122 Z1342 122),Z5765,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u48 Z2038 48),Z6755,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2986 122),Z7406,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z668 u69 69),Z5078,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1512 85),Z6016,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z6924,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3191 122),Z7542,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z175,Z3528,Z175,Z175⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5291,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1760 u97 97),Z6276,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2484 112),Z7094,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨Z1168,Z5564,Z1168,Z1168⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨Z2777,Z7260,Z2777,Z2777⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4903,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1388,Z5815,Z1388,Z1388⟩,⟨(R u112 Z2076 112),Z6792,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3034 123),Z7440,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z704,Z5137,Z704,Z704⟩,⟨(R u96 Z1556 96),Z6062,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2334 105),Z6953,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7596,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3618,Z191,Z191⟩,⟨Z1005,Z5337,Z1005,Z1005⟩,⟨Z1810,Z6318,Z1810,Z1810⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7129,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z360,Z3863,Z360,Z360⟩,⟨(R u32 Z1216 32),Z5679,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z6606,Z1971,Z1971⟩,⟨(R (R Z2813 u51 51) u53 53),Z7303,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z564 u73 73),Z4956,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1426 32),Z5868,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2169 105),Z6831,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7474,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z745,Z5164,Z745,Z745⟩,⟨(R u96 Z1599 96),Z6112,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6987,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3434,Z7762,(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5217,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z6174,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7044,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z286,Z3675,Z286,Z286⟩,⟨Z1040,Z5381,Z1040,Z1040⟩,⟨Z1854,Z6384,Z1854,Z1854⟩,⟨Z2666,Z7188,Z2666,Z2666⟩⟩,⟨⟨Z459,Z4758,Z459,Z459⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5733,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2016,Z6726,Z2016,Z2016⟩,⟨Z2866,Z7372,Z2866,Z2866⟩⟩,⟨⟨(R u5 Z626 5),Z5062,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R Z1487 u21 21),Z5974,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2249 48),Z6892,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7521,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨Z928,Z5264,Z928,Z928⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6240,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7074,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u5 Z303 5),Z3762,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u85 Z1126 85),Z5505,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6446,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2749,Z7242,Z2749,Z2749⟩⟩,⟨⟨Z505,Z4849,Z505,Z505⟩,⟨(R u122 Z1349 122),Z5778,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2047 48),Z6765,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2991 122),Z7413,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z676,Z5101,Z676,Z676⟩,⟨(R u32 Z1522 32),Z6032,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,⟨Z3211,Z7556,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z179,Z3553,Z179,Z179⟩,⟨Z972,Z5304,Z972,Z972⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z7099,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z345,Z3826,Z345,Z345⟩,⟨(R u85 Z1185 85),Z5585,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1954,Z6548,Z1954,Z1954⟩,⟨(R Z2781 u117 117),Z7267,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z544,Z4911,Z544,Z544⟩,⟨(R u123 Z1395 123),Z5830,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6797,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R u123 Z3044 123),Z7448,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z720,Z5142,Z720,Z720⟩,⟨(R u96 Z1560 96),Z6078,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2340 105),Z6960,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7607,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3633,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1018,Z5353,Z1018,Z1018⟩,⟨(R Z1815 u97 97),Z6332,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),Z7137,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z377,Z3873,Z377,Z377⟩,⟨(R u96 Z1229 96),Z5702,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6616,Z1977,Z1977⟩,⟨Z2822,Z7319,Z2822,Z2822⟩⟩,⟨⟨Z573,Z5002,Z573,Z573⟩,⟨(R u96 Z1440 96),Z5872,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2182 122),Z6840,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3094 122),Z7482,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z749,Z5183,Z749,Z749⟩,⟨(R u96 Z1603 96),Z6126,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7000,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,Z7704,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3452,Z7775,Z87⟩,⟨(R (R Z904 u2 2) u17 17),Z5233,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1651 96),Z6184,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7053,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5395,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1860,Z6400,Z1860,Z1860⟩,⟨Z2671,Z7194,Z2671,Z2671⟩⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨(R Z1330 u58 58),Z5745,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2020,Z6737,Z2020,Z2020⟩,⟨Z2887,Z7387,Z2887,Z2887⟩⟩,⟨⟨(R u5 Z633 5),Z5066,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u85 Z1501 85),Z5992,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2260 48),Z6903,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7527,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3501,Z161,Z161⟩,⟨(R Z933 u81 81),Z5269,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1750,Z6254,Z1750,Z1750⟩,⟨(R u112 Z2476 112),Z7081,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3794,Z310,Z310⟩,⟨(R u85 Z1130 85),Z5537,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6500,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7248,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z509 u73 73),Z4862,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1354,Z5784,Z1354,Z1354⟩,⟨(R u112 Z2061 112),Z6779,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7418,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z680,Z5113,Z680,Z680⟩,⟨(R u32 Z1532 32),Z6040,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u41 41),Z6940,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R u123 Z3248 123),Z7579,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨Z183,Z3564,Z183,Z183⟩,⟨(R Z986 u81 81),Z5309,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6300,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z7118,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3830,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1189 85),Z5624,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1958,Z6568,Z1958,Z1958⟩,⟨(R Z2785 u117 117),Z7279,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u123 Z1401 123),Z5837,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2154,Z6807,Z2154,Z2154⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7455,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z735,Z5146,Z735,Z735⟩,⟨(R u32 Z1574 32),Z6088,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6965,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7622,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3642,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨Z1820,Z6348,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7144,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3877,Z382,Z382⟩,⟨(R u96 Z1238 96),Z5709,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1994,Z6656,Z1994,Z1994⟩,⟨Z2832,Z7344,Z2832,Z2832⟩⟩,⟨⟨Z593,Z5015,Z593,Z593⟩,⟨(R u96 Z1450 96),Z5887,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z6850,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨Z3109,Z7492,Z3109,Z3109⟩⟩,⟨⟨Z771,Z5188,Z771,Z771⟩,⟨(R u96 Z1607 96),Z6134,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z7010,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7711,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3420,Z7740,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z777,Z5197,Z777,Z777⟩,⟨(R u32 Z1633 32),Z6148,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z7026,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u5 Z257 5),Z3651,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1030,Z5373,Z1030,Z1030⟩,⟨Z1843,Z6366,Z1843,Z1843⟩,⟨Z2648,Z7159,Z2648,Z2648⟩⟩,⟨⟨Z391,Z3882,Z391,Z391⟩,⟨Z1254,Z5720,Z1254,Z1254⟩,⟨Z2006,Z6686,Z2006,Z2006⟩,⟨(R Z2837 u117 117),Z7352,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z614,Z5055,Z614,Z614⟩,⟨(R u96 Z1458 96),Z5956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 (R u105 Z2227 105) 123),Z6873,(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨(R u57 Z3118 57),Z7500,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7803,(R u65 Z125 65)⟩,⟨Z920,Z5248,Z920,Z920⟩,⟨(R u96 Z1656 96),Z6212,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z7060,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3733,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨Z1867,Z6416,Z1867,Z1867⟩,⟨Z2676,Z7207,Z2676,Z2676⟩⟩,⟨⟨Z498,Z4790,Z498,Z498⟩,⟨Z1339,Z5760,Z1339,Z1339⟩,⟨Z2025,Z6747,Z2025,Z2025⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7402,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z660,Z5071,Z660,Z660⟩,⟨(R u85 Z1509 85),Z6006,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2275 112),Z6912,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z7538,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z172,Z3510,Z172,Z172⟩,⟨(R (R Z958 u17 17) u51 51),Z5284,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1755,Z6270,Z1755,Z1755⟩,⟨(R u112 Z2481 112),Z7087,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z331,Z3813,Z331,Z331⟩,⟨Z1147,Z5561,Z1147,Z1147⟩,⟨Z1934,Z6516,Z1934,Z1934⟩,⟨Z2774,Z7256,Z2774,Z2774⟩⟩,⟨⟨Z522,Z4875,Z522,Z522⟩,⟨Z1372,Z5795,Z1372,Z1372⟩,⟨(R u112 Z2071 112),Z6785,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3031 123),Z7436,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨(R u96 Z1547 96),Z6050,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2328 105),Z6948,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z188,Z3615,Z188,Z188⟩,⟨Z993,Z5332,Z993,Z993⟩,⟨Z1799,Z6314,Z1799,Z1799⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7124,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z356,Z3860,Z356,Z356⟩,⟨(R u32 Z1209 32),Z5668,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1966,Z6584,Z1966,Z1966⟩,⟨Z2807,Z7298,Z2807,Z2807⟩⟩,⟨⟨(R Z560 u73 73),Z4942,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1419 32),Z5862,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2166 105),Z6817,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R Z3077 u59 59),Z7463,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z740,Z5154,Z740,Z740⟩,⟨(R u32 Z1579 32),Z6106,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z6983,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7691,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3428,Z7747,(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5204,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z6166,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z7040,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z267,Z3663,Z267,Z267⟩,⟨Z1037,Z5377,Z1037,Z1037⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨Z2660,Z7177,Z2660,Z2660⟩⟩,⟨⟨Z403,Z4751,Z403,Z403⟩,⟨(R (R Z1302 u81 81) u121 121),Z5729,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2013,Z6718,Z2013,Z2013⟩,⟨Z2862,Z7364,Z2862,Z2862⟩⟩,⟨⟨(R u5 Z620 5),Z5059,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z1476,Z5964,Z1476,Z1476⟩,⟨(R u123 (R u105 Z2231 105) 123),Z6888,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3141,Z7516,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,Z7814,(R u65 Z129 65)⟩,⟨Z924,Z5261,Z924,Z924⟩,⟨Z1723,Z6230,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z7071,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z299,Z3759,Z299,Z299⟩,⟨(R u85 Z1122 85),Z5459,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨Z2680,Z7238,Z2680,Z2680⟩⟩,⟨⟨Z502,Z4828,Z502,Z502⟩,⟨(R u122 Z1343 122),Z5766,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u48 Z2039 48),Z6756,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2987 122),Z7407,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5083,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,Z6026,Z1515,Z1515⟩,⟨(R u112 Z2285 112),Z6927,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u122 Z3201 122),Z7545,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨Z176,Z3531,Z176,Z176⟩,⟨Z967,Z5293,Z967,Z967⟩,⟨(R Z1761 u97 97),Z6278,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2485 112),Z7096,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3821,Z336,Z336⟩,⟨(R u85 Z1175 85),Z5579,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1950,Z6536,Z1950,Z1950⟩,⟨Z2778,Z7261,Z2778,Z2778⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4904,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1389,Z5816,Z1389,Z1389⟩,⟨(R u105 Z2110 105),Z6793,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u123 Z3035 123),Z7444,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z706,Z5138,Z706,Z706⟩,⟨(R u96 Z1557 96),Z6064,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,Z6954,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7597,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z192,Z3619,Z192,Z192⟩,⟨Z1015,Z5338,Z1015,Z1015⟩,⟨(R Z1812 u97 97),Z6326,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2604 113),Z7131,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3864,Z366,Z366⟩,⟨(R u32 Z1218 32),Z5686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6608,Z1972,Z1972⟩,⟨Z2818,Z7307,Z2818,Z2818⟩⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R u32 Z1430 32),Z5869,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6833,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7475,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z746,Z5167,Z746,Z746⟩,⟨(R u96 Z1600 96),Z6114,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6988,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3355,Z7699,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3437,Z7765,(R u65 Z69 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5225,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z6178,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z7045,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z287,Z3677,Z287,Z287⟩,⟨Z1041,Z5389,Z1041,Z1041⟩,⟨Z1857,Z6386,Z1857,Z1857⟩,⟨Z2668,Z7189,Z2668,Z2668⟩⟩,⟨⟨Z471,Z4759,Z471,Z471⟩,⟨Z1307,Z5738,Z1307,Z1307⟩,⟨Z2017,Z6730,Z2017,Z2017⟩,⟨Z2873,Z7373,Z2873,Z2873⟩⟩,⟨⟨(R u5 Z627 5),Z5063,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u85 Z1497 85),Z5978,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2254 48),Z6893,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3154 u121 121),Z7522,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z158,Z3496,Z158,Z158⟩,⟨(R Z930 u81 81),Z5265,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6242,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7076,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u5 Z304 5),Z3763,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u85 Z1127 85),Z5508,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1899,Z6448,Z1899,Z1899⟩,⟨Z2750,Z7243,Z2750,Z2750⟩⟩,⟨⟨(R Z506 u73 73),Z4854,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1350,Z5779,Z1350,Z1350⟩,⟨(R u48 Z2048 48),Z6768,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2992 122),Z7414,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z677,Z5105,Z677,Z677⟩,⟨(R u32 Z1523 32),Z6034,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z6936,Z2305,Z2305⟩,⟨(R Z3233 u59 59),Z7560,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z180,Z3555,Z180,Z180⟩,⟨(R Z983 u81 81),Z5305,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6294,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z346,Z3827,Z346,Z346⟩,⟨(R u85 Z1186 85),Z5586,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1955,Z6552,Z1955,Z1955⟩,⟨(R Z2782 u117 117),Z7268,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨(R u123 Z1396 123),Z5831,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6798,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R u123 Z3045 123),Z7449,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z721,Z5143,Z721,Z721⟩,⟨(R u96 Z1561 96),Z6080,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z6961,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7608,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3635,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1019,Z5359,Z1019,Z1019⟩,⟨(R Z1817 u97 97),Z6334,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2614 113),Z7139,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z378,Z3874,Z378,Z378⟩,⟨(R u96 Z1232 96),Z5704,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,Z6626,Z1989,Z1989⟩,⟨Z2823,Z7324,Z2823,Z2823⟩⟩,⟨⟨Z588,Z5007,Z588,Z588⟩,⟨(R u96 Z1444 96),Z5874,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,⟨Z3105,Z7485,Z3105,Z3105⟩⟩,⟨⟨Z761,Z5184,Z761,Z761⟩,⟨(R u96 Z1604 96),Z6128,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7706,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3454,Z7782,(R u65 Z115 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5236,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6194,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7055,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z291,Z3715,Z291,Z291⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5408,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1863,Z6406,Z1863,Z1863⟩,⟨Z2672,Z7196,Z2672,Z2672⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4774,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1333 u58 58),Z5746,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2021,Z6738,Z2021,Z2021⟩,⟨Z2888,Z7394,Z2888,Z2888⟩⟩,⟨⟨Z634,Z5067,Z634,Z634⟩,⟨(R u85 Z1503 85),Z5994,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2261 48),Z6906,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3167,Z7530,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3503,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z934 u81 81),Z5271,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,Z6258,Z1751,Z1751⟩,⟨(R u112 Z2477 112),Z7082,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u5 Z314 5),Z3799,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u85 Z1131 85),Z5543,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6502,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7249,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z510 u73 73),Z4863,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z6780,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7419,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z689,Z5114,Z689,Z689⟩,⟨(R u32 Z1533 32),Z6042,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2317 u41 41),Z6941,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R u123 Z3250 123),Z7580,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z184,Z3566,Z184,Z184⟩,⟨(R Z988 u81 81),Z5312,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6306,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7119,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R Z350 u69 69),Z3831,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1190 85),Z5649,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1959,Z6570,Z1959,Z1959⟩,⟨Z2787,Z7282,Z2787,Z2787⟩⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨(R u123 Z1402 123),Z5849,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6808,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7456,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z736,Z5147,Z736,Z736⟩,⟨(R u32 Z1575 32),Z6098,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6966,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7626,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1024,Z5365,Z1024,Z1024⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨Z2628,Z7146,Z2628,Z2628⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨(R u96 Z1241 96),Z5712,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1996,Z6660,Z1996,Z1996⟩,⟨Z2833,Z7345,Z2833,Z2833⟩⟩,⟨⟨Z600,Z5017,Z600,Z600⟩,⟨(R u96 Z1451 96),Z5891,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2219 105),Z6855,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u57 Z3111 57),Z7493,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z772,Z5189,Z772,Z772⟩,⟨(R u32 Z1627 32),Z6136,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),Z7011,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7718,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3422,Z7742,(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5198,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z6150,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),Z7030,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨Z1031,Z5374,Z1031,Z1031⟩,⟨Z1844,Z6368,Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),Z7162,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R u57 Z1258 57),Z5723,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2007,Z6688,Z2007,Z2007⟩,⟨(R Z2839 u117 117),Z7354,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z616,Z5056,Z616,Z616⟩,⟨Z1463,Z5958,Z1463,Z1463⟩,⟨(R u105 Z2228 105),Z6877,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3121,Z7512,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7804,(R u65 Z126 65)⟩,⟨Z921,Z5253,Z921,Z921⟩,⟨(R u96 Z1657 96),Z6214,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7067,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3739,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1116 u21 21),Z5416,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1868,Z6418,Z1868,Z1868⟩,⟨Z2677,Z7211,Z2677,Z2677⟩⟩,⟨⟨Z499,Z4803,Z499,Z499⟩,⟨(R u122 Z1340 122),Z5763,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2027,Z6751,Z2027,Z2027⟩,⟨(R u122 Z2984 122),Z7403,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5072,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1510 85),Z6008,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2279 112),Z6918,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3184 u58 58),Z7540,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z173,Z3512,Z173,Z173⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5287,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,⟨(R u112 Z2482 112),Z7089,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z332,Z3816,Z332,Z332⟩,⟨Z1148,Z5562,Z1148,Z1148⟩,⟨Z1943,Z6520,Z1943,Z1943⟩,⟨Z2775,Z7257,Z2775,Z2775⟩⟩,⟨⟨Z531,Z4878,Z531,Z531⟩,⟨Z1374,Z5809,Z1374,Z1374⟩,⟨(R u112 Z2073 112),Z6787,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3032 123),Z7438,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z697,Z5128,Z697,Z697⟩,⟨(R u96 Z1548 96),Z6052,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2332 105),Z6950,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7589,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z189,Z3616,Z189,Z189⟩,⟨Z999,Z5335,Z999,Z999⟩,⟨Z1800,Z6316,Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z7127,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3861,Z357,Z357⟩,⟨(R u32 Z1210 32),Z5669,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z6588,Z1968,Z1968⟩,⟨(R (R Z2809 u51 51) u53 53),Z7299,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z561 u73 73),Z4943,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1420 32),Z5863,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2167 105),Z6829,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3078 u58 58),Z7464,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z741,Z5156,Z741,Z741⟩,⟨(R u32 Z1580 32),Z6108,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6984,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7692,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3430,Z7754,(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5205,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z6168,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7042,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z284,Z3668,Z284,Z284⟩,⟨Z1038,Z5378,Z1038,Z1038⟩,⟨Z1852,Z6380,Z1852,Z1852⟩,⟨Z2663,Z7180,Z2663,Z2663⟩⟩,⟨⟨Z404,Z4752,Z404,Z404⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5730,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2014,Z6720,Z2014,Z2014⟩,⟨Z2864,Z7369,Z2864,Z2864⟩⟩,⟨⟨Z621,Z5060,Z621,Z621⟩,⟨Z1482,Z5966,Z1482,Z1482⟩,⟨(R u123 Z2235 123),Z6890,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3147,Z7517,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7836,(R u65 Z130 65)⟩,⟨Z926,Z5262,Z926,Z926⟩,⟨(R (R Z1733 u33 33) u50 50),Z6234,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z7072,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R u85 Z1124 85),Z5480,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1873,Z6432,Z1873,Z1873⟩,⟨Z2734,Z7239,Z2734,Z2734⟩⟩,⟨⟨Z503,Z4839,Z503,Z503⟩,⟨Z1347,Z5767,Z1347,Z1347⟩,⟨(R u48 Z2044 48),Z6758,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2988 122),Z7410,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5087,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z6028,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6932,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u122 Z3202 122),Z7552,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨Z177,Z3533,Z177,Z177⟩,⟨Z968,Z5298,Z968,Z968⟩,⟨(R Z1762 u97 97),Z6280,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2487 112),Z7097,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R u85 Z1177 85),Z5581,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1951,Z6538,Z1951,Z1951⟩,⟨Z2779,Z7264,Z2779,Z2779⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4905,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1390 123),Z5828,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6795,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u123 Z3042 123),Z7445,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z714,Z5140,Z714,Z714⟩,⟨(R u96 Z1558 96),Z6066,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2338 105),Z6955,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7604,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z193,Z3620,Z193,Z193⟩,⟨Z1016,Z5339,Z1016,Z1016⟩,⟨(R Z1813 u97 97),Z6328,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2605 113),Z7133,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨(R u32 Z1219 32),Z5692,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,Z6612,Z1974,Z1974⟩,⟨Z2819,Z7312,Z2819,Z2819⟩⟩,⟨⟨Z567,Z4992,Z567,Z567⟩,⟨(R u32 Z1431 32),Z5870,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2171 105),Z6835,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u123 Z3086 123),Z7478,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z747,Z5173,Z747,Z747⟩,⟨(R u96 Z1601 96),Z6118,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z6993,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,Z7700,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3439,Z7770,(R u65 Z70 65)⟩,⟨Z883,Z5227,Z883,Z883⟩,⟨(R u96 Z1649 96),Z6180,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7047,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z3680,Z288,Z288⟩,⟨(R u85 Z1070 85),Z5393,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1858,Z6388,Z1858,Z1858⟩,⟨Z2669,Z7192,Z2669,Z2669⟩⟩,⟨⟨Z472,Z4763,Z472,Z472⟩,⟨Z1312,Z5743,Z1312,Z1312⟩,⟨Z2018,Z6734,Z2018,Z2018⟩,⟨Z2876,Z7376,Z2876,Z2876⟩⟩,⟨⟨Z628,Z5064,Z628,Z628⟩,⟨Z1498,Z5986,Z1498,Z1498⟩,⟨(R u48 Z2255 48),Z6895,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7523,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z159,Z159⟩,⟨(R Z931 u81 81),Z5266,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6244,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7077,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3764,Z308,Z308⟩,⟨(R u85 Z1128 85),Z5511,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6494,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2754,Z7244,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u73 73),Z4859,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u122 Z1351 122),Z5780,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2050 48),Z6771,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7415,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z678,Z5107,Z678,Z678⟩,⟨(R u32 Z1530 32),Z6036,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z6937,Z2311,Z2311⟩,⟨(R Z3234 u59 59),Z7563,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z181,Z3559,Z181,Z181⟩,⟨(R Z984 u81 81),Z5306,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6296,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7102,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z347 u69 69),Z3828,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1187 85),Z5597,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨(R Z2783 u117 117),Z7271,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z546,Z4921,Z546,Z546⟩,⟨(R u123 Z1399 123),Z5832,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6802,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7452,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z723,Z5144,Z723,Z723⟩,⟨Z1572,Z6084,Z1572,Z1572⟩,⟨Z2345,Z6962,Z2345,Z2345⟩,⟨Z3318,Z7611,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3639,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1021,Z5360,Z1021,Z1021⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7140,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z379,Z3875,Z379,Z379⟩,⟨(R u96 Z1235 96),Z5706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z6628,Z1990,Z1990⟩,⟨Z2830,Z7331,Z2830,Z2830⟩⟩,⟨⟨Z590,Z5012,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5875,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6847,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u57 Z3106 57),Z7490,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z767,Z5185,Z767,Z767⟩,⟨(R u96 Z1605 96),Z6130,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7004,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7707,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3455,Z7786,(R u65 Z116 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5237,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z6196,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z7057,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5409,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1864,Z6408,Z1864,Z1864⟩,⟨Z2673,Z7198,Z2673,Z2673⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4779,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1335,Z5747,Z1335,Z1335⟩,⟨Z2022,Z6739,Z2022,Z2022⟩,⟨Z2890,Z7398,Z2890,Z2890⟩⟩,⟨⟨(R u5 Z638 5),Z5068,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨(R u112 Z2269 112),Z6907,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3179 u58 58),Z7531,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3505,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z936,Z5272,Z936,Z936⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨(R u112 Z2478 112),Z7084,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u5 Z315 5),Z3800,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1133,Z5547,Z1133,Z1133⟩,⟨Z1924,Z6504,Z1924,Z1924⟩,⟨Z2771,Z7251,Z2771,Z2771⟩⟩,⟨⟨Z512,Z4865,Z512,Z512⟩,⟨Z1362,Z5787,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z6782,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7422,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z692,Z5116,Z692,Z692⟩,⟨(R u32 Z1534 32),Z6044,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z6942,Z2319,Z2319⟩,⟨(R u123 Z3254 123),Z7582,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨Z185,Z3589,Z185,Z185⟩,⟨Z989,Z5317,Z989,Z989⟩,⟨Z1796,Z6308,Z1796,Z1796⟩,⟨(R u113 Z2554 113),Z7120,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1191,Z5652,Z1191,Z1191⟩,⟨Z1960,Z6572,Z1960,Z1960⟩,⟨Z2795,Z7293,Z2795,Z2795⟩⟩,⟨⟨Z556,Z4938,Z556,Z556⟩,⟨(R u123 Z1404 123),Z5851,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2162 u58 58),Z6810,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7457,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z737,Z5148,Z737,Z737⟩,⟨(R u32 Z1576 32),Z6100,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6967,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7629,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3645,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1025,Z5368,Z1025,Z1025⟩,⟨Z1822,Z6358,Z1822,Z1822⟩,⟨Z2645,Z7147,Z2645,Z2645⟩⟩,⟨⟨Z385,Z3879,Z385,Z385⟩,⟨(R u96 Z1242 96),Z5713,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1997,Z6670,Z1997,Z1997⟩,⟨(R Z2834 u117 117),Z7347,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z605,Z5020,Z605,Z605⟩,⟨(R u96 Z1452 96),Z5930,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2223 123),Z6857,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 Z3112 57),Z7495,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z773,Z5191,Z773,Z773⟩,⟨(R u32 Z1628 32),Z6138,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),Z7012,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,Z7719,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3424,Z7743,(R u65 Z63 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5200,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z6152,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z7033,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z262,Z3658,Z262,Z262⟩,⟨Z1034,Z5375,Z1034,Z1034⟩,⟨Z1845,Z6370,Z1845,Z1845⟩,⟨(R (R Z2652 u50 50) u51 51),Z7166,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z395,Z3886,Z395,Z395⟩,⟨(R (R Z1275 u9 9) u17 17),Z5724,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2009,Z6700,Z2009,Z2009⟩,⟨Z2840,Z7361,Z2840,Z2840⟩⟩,⟨⟨Z617,Z5057,Z617,Z617⟩,⟨Z1466,Z5960,Z1466,Z1466⟩,⟨(R u123 (R u105 Z2229 105) 123),Z6886,(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨(R u57 Z3124 57),Z7513,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7807,(R u65 Z127 65)⟩,⟨Z922,Z5257,Z922,Z922⟩,⟨(R u96 Z1658 96),Z6216,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7068,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3756,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1119 u21 21),Z5417,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1869,Z6420,Z1869,Z1869⟩,⟨Z2678,Z7219,Z2678,Z2678⟩⟩,⟨⟨Z500,Z4812,Z500,Z500⟩,⟨Z1341,Z5764,Z1341,Z1341⟩,⟨Z2028,Z6754,Z2028,Z2028⟩,⟨(R u122 Z2985 122),Z7405,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5076,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1511,Z6012,Z1511,Z1511⟩,⟨(R u112 Z2280 112),Z6921,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3189 122),Z7541,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨Z174,Z3527,Z174,Z174⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5288,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1759 u97 97),Z6274,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2483 112),Z7091,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,⟨Z1167,Z5563,Z1167,Z1167⟩,⟨Z1946,Z6532,Z1946,Z1946⟩,⟨Z2776,Z7259,Z2776,Z2776⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4900,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1377,Z5813,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z6789,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3033 123),Z7439,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z702,Z5133,Z702,Z702⟩,⟨(R u96 Z1549 96),Z6058,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2333 105),Z6951,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7591,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z190,Z3617,Z190,Z190⟩,⟨Z1001,Z5336,Z1001,Z1001⟩,⟨Z1809,Z6317,Z1809,Z1809⟩,⟨(R u113 Z2602 113),Z7128,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,Z3862,Z359,Z359⟩,⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1969,Z6600,Z1969,Z1969⟩,⟨(R (R Z2810 u51 51) u53 53),Z7301,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z562 u73 73),Z4944,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1425 32),Z5865,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6830,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7467,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z742,Z5160,Z742,Z742⟩,⟨(R u32 Z1582 32),Z6110,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6986,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7693,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3433,Z7758,(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5211,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z6170,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z7043,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨Z1039,Z5380,Z1039,Z1039⟩,⟨Z1853,Z6382,Z1853,Z1853⟩,⟨Z2664,Z7187,Z2664,Z2664⟩⟩,⟨⟨Z405,Z4757,Z405,Z405⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5731,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2015,Z6723,Z2015,Z2015⟩,⟨Z2865,Z7371,Z2865,Z2865⟩⟩,⟨⟨Z622,Z5061,Z622,Z622⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z6891,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7518,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z7839,Z139⟩,⟨Z927,Z5263,Z927,Z927⟩,⟨(R (R Z1734 u2 2) u33 33),Z6238,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2471 48),Z7073,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u5 Z302 5),Z3761,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u85 Z1125 85),Z5483,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u5 Z1880 5),Z6436,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2748,Z7240,Z2748,Z2748⟩⟩,⟨⟨Z504,Z4848,Z504,Z504⟩,⟨(R u122 Z1348 122),Z5773,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2045 48),Z6763,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2990 122),Z7412,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u32 Z1521 32),Z6030,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6933,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3208,Z7553,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z178,Z3534,Z178,Z178⟩,⟨Z969,Z5303,Z969,Z969⟩,⟨(R Z1763 u97 97),Z6290,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2506 113),Z7098,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,⟨(R u85 Z1178 85),Z5583,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1953,Z6546,Z1953,Z1953⟩,⟨Z2780,Z7266,Z2780,Z2780⟩⟩,⟨⟨Z543,Z4910,Z543,Z543⟩,⟨Z1394,Z5829,Z1394,Z1394⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6796,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R u123 Z3043 123),Z7447,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z719,Z5141,Z719,Z719⟩,⟨(R u96 Z1559 96),Z6070,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2339 105),Z6958,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7606,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3632,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1017,Z5342,Z1017,Z1017⟩,⟨(R Z1814 u97 97),Z6330,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7136,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z374,Z3868,Z374,Z374⟩,⟨(R u32 Z1221 32),Z5697,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,Z6614,Z1976,Z1976⟩,⟨Z2821,Z7316,Z2821,Z2821⟩⟩,⟨⟨Z569,Z5001,Z569,Z569⟩,⟨(R u32 Z1432 32),Z5871,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6838,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R u123 Z3087 123),Z7479,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z748,Z5178,Z748,Z748⟩,⟨(R u96 Z1602 96),Z6120,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6996,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,Z7701,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3451,Z7772,(R u65 Z71 65)⟩,⟨Z894,Z5230,Z894,Z894⟩,⟨(R u96 Z1650 96),Z6182,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7052,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5394,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1859,Z6398,Z1859,Z1859⟩,⟨Z2670,Z7193,Z2670,Z2670⟩⟩,⟨⟨Z475,Z4767,Z475,Z475⟩,⟨Z1315,Z5744,Z1315,Z1315⟩,⟨Z2019,Z6735,Z2019,Z2019⟩,⟨Z2879,Z7383,Z2879,Z2879⟩⟩,⟨⟨(R u5 Z632 5),Z5065,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u85 Z1500 85),Z5990,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2259 48),Z6900,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7525,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z160,Z3500,Z160,Z160⟩,⟨(R Z932 u81 81),Z5267,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1749,Z6250,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z7078,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3793,Z309,Z309⟩,⟨(R u85 Z1129 85),Z5531,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6498,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7247,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z4861,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u122 Z1353 122),Z5782,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2058 112),Z6778,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7417,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z679,Z5110,Z679,Z679⟩,⟨(R u32 Z1531 32),Z6038,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6938,Z2315,Z2315⟩,⟨Z3235,Z7578,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z182,Z3560,Z182,Z182⟩,⟨(R Z985 u81 81),Z5308,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6298,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z7106,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3829,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1188 85),Z5603,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1957,Z6566,Z1957,Z1957⟩,⟨(R Z2784 u117 117),Z7278,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z547,Z4926,Z547,Z547⟩,⟨Z1400,Z5834,Z1400,Z1400⟩,⟨Z2136,Z6805,Z2136,Z2136⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7453,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z724,Z5145,Z724,Z724⟩,⟨(R u32 Z1573 32),Z6086,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6963,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7618,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3641,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1022,Z5362,Z1022,Z1022⟩,⟨Z1819,Z6346,Z1819,Z1819⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7141,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,⟨(R u96 Z1236 96),Z5707,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1993,Z6654,Z1993,Z1993⟩,⟨Z2831,Z7343,Z2831,Z2831⟩⟩,⟨⟨Z591,Z5014,Z591,Z591⟩,⟨(R u96 Z1446 96),Z5879,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2217 105),Z6848,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3108,Z7491,Z3108,Z3108⟩⟩,⟨⟨Z768,Z5186,Z768,Z768⟩,⟨(R u96 Z1606 96),Z6132,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7008,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7708,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3456,Z7790,(R u65 Z117 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5242,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z6200,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7058,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨Z1095,Z5410,Z1095,Z1095⟩,⟨Z1865,Z6410,Z1865,Z1865⟩,⟨Z2674,Z7201,Z2674,Z2674⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4785,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1336,Z5749,Z1336,Z1336⟩,⟨Z2023,Z6740,Z2023,Z2023⟩,⟨Z2891,Z7400,Z2891,Z2891⟩⟩,⟨⟨Z647,Z5069,Z647,Z647⟩,⟨(R u85 Z1506 85),Z5998,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z6908,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u58 58),Z7533,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3506,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z941,Z5276,Z941,Z941⟩,⟨Z1753,Z6262,Z1753,Z1753⟩,⟨(R u112 Z2479 112),Z7085,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u5 Z316 5),Z3810,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1138,Z5548,Z1138,Z1138⟩,⟨Z1930,Z6510,Z1930,Z1930⟩,⟨Z2772,Z7252,Z2772,Z2772⟩⟩,⟨⟨Z518,Z4866,Z518,Z518⟩,⟨Z1363,Z5788,Z1363,Z1363⟩,⟨(R u112 Z2067 112),Z6783,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2998 122),Z7434,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z693,Z5117,Z693,Z693⟩,⟨(R u32 Z1535 32),Z6046,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2326 105),Z6945,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u123 Z3255 123),Z7583,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z186,Z3613,Z186,Z186⟩,⟨Z990,Z5322,Z990,Z990⟩,⟨Z1797,Z6310,Z1797,Z1797⟩,⟨(R u113 Z2555 113),Z7122,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1193,Z5658,Z1193,Z1193⟩,⟨Z1962,Z6578,Z1962,Z1962⟩,⟨Z2796,Z7294,Z2796,Z2796⟩⟩,⟨⟨Z557,Z4939,Z557,Z557⟩,⟨(R u123 Z1406 123),Z5852,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u105 Z2164 105),Z6812,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3052,Z7460,Z3052,Z3052⟩⟩,⟨⟨Z738,Z5151,Z738,Z738⟩,⟨(R u32 Z1577 32),Z6102,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6970,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7688,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3647,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1027,Z5369,Z1027,Z1027⟩,⟨Z1828,Z6360,Z1828,Z1828⟩,⟨Z2646,Z7151,Z2646,Z2646⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨(R u96 Z1245 96),Z5714,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2001,Z6672,Z2001,Z2001⟩,⟨(R Z2835 u117 117),Z7348,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z606,Z5028,Z606,Z606⟩,⟨(R u96 Z1456 96),Z5934,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,Z6862,Z2224,Z2224⟩,⟨Z3115,Z7496,Z3115,Z3115⟩⟩,⟨⟨Z774,Z5192,Z774,Z774⟩,⟨(R u32 Z1629 32),Z6140,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z7015,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,Z7722,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36142 ok36142)
