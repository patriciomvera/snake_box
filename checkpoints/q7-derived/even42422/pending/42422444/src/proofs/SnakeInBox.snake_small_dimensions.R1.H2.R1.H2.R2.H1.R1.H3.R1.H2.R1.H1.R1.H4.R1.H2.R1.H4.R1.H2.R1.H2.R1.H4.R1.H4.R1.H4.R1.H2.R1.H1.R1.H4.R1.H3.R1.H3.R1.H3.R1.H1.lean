import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s34750 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1144052860663316666) (lf 1125990074983677978) (lf 1106053)) (node (lf 270361) (lf 7379508356586416799760) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 9298077843139431333934) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126021967399051466) (lf 1157554859760517188) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 614415) (lf 3195157) (lf 129753513033766) (lf 614415)) (node (lf 59926403915789) (lf 9372062965723380514840) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486237360290627659) (lf 8855419050058031251528) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9445732885817342951584) (lf 8781397851398063046664) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316511015053) (lf 3293511) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363464596172608667668) (lf 9371927859933582409756) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8781650092566125297862) (lf 1157555955245629448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441600868396) (lf 9224038647673139658766) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091067) (lf 7379508369780556333096) (lf 16980091067) (lf 16980091067)) (node (lf 14295802005) (lf 1157555956185153558) (lf 14295802005) (lf 14295802005)) (node (lf 9445818463007429755056) (lf 108861583835156) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13221798021) (lf 9445872513899808129212) (lf 1044942872669356058) (lf 13221798021)) (node (lf 1026919682631073957) (lf 9372026932528314974224) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167328839) (lf 9372080992216517935150) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832803997) (lf 1157555961688080488) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3391773) (lf 127556637229126) (lf 112711552868493)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 9372062994310682837068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876133) (lf 8781559980984648679432) (lf 1876133) (lf 1876133))) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 7895990176750040891422) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965201) (lf 17248124940) (lf 7583965201) (lf 7583965201)) (node (lf 139104127393965) (lf 7748371179367729233934) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7969822190145161560200) (lf 963877533915988008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 7822347321140702724136) (lf 8523341855) (lf 8523341855)) (node (lf 122609976631447) (lf 11006148641) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800343) (lf 747680004065935382) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 40134926016521) (lf 1056881) (lf 7453232293481722200100) (lf 40134926016521)) (node (lf 1035927981128999046) (lf 7600770210677578252312) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 9372080996614564446262) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070927) (lf 6124985639985762959368) (lf 14967070927) (lf 14967070927))) (node (node (lf 3154370575) (lf 3227943) (lf 137454926381166) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9372026971011221946454) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500509225) (lf 8559964867118130970636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108257235077) (lf 3342697) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 8855274911780210950174) (lf 3825639449) (lf 3825639449)) (node (lf 118211795902611) (lf 1157532865903755278) (lf 118211795902611) (lf 118211795902611)) (node (lf 140203907735787) (lf 7453367389375915655182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51129237069837) (lf 981897981551394894) (lf 51129237069837) (lf 51129237069837)) (node (lf 499761) (lf 9372062974519473537064) (lf 499761) (lf 499761)) (node (lf 5973286937) (lf 1157552658723962918) (lf 5973286937) (lf 5973286937)) (node (lf 1693423836756508728) (lf 8781388851895389683734) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 110511187370117) (lf 3211529) (lf 7453376408669798318116) (lf 110511187370117)) (node (lf 128104447402121) (lf 7600878297068635340824) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 9298140900131284402234) (lf 128107132035269) (lf 128107132035269)) (node (lf 663585) (lf 909801896485797896) (lf 663585) (lf 663585))) (node (node (lf 927837190414786694) (lf 3408193) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686381) (lf 7822320292945868685340) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330831) (lf 725156514947497992) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150634525732254580904) (lf 111060070252556) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1252047979033067543) (lf 3375481) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845873339) (lf 8855419026968287068190) (lf 16845873339) (lf 16845873339)) (node (lf 12544200349672429617172) (lf 1157552657516003348) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9372022478413690945710) (lf 891794094777647124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52231030431771) (lf 6862891436130552741904) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 8855419034664868462636) (lf 2105529) (lf 2105529)) (node (lf 52232909840411) (lf 17248698450) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389615675) (lf 7453376400973216923670) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1597575) (lf 68727732019293) (lf 1125991174495322138) (lf 1597575)) (node (lf 1319065) (lf 8043618164838932889616) (lf 1319065) (lf 1319065)) (node (lf 125907840311429) (lf 8855364992568851546158) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241869853) (lf 1157540566243360838) (lf 6241869853) (lf 6241869853))) (node (node (lf 1946296333) (lf 3326229) (lf 8781559997477323096102) (lf 1946296333)) (node (lf 130304007577765) (lf 6420178592157042720796) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314800843) (lf 9372062992111659581512) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925351) (lf 115457848393736) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559497) (lf 3244363) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058213) (lf 6715371534432717832222) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125265038) (lf 1157506477490077708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 9224047654872394416142) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 9371765736944066543656) (lf 12684992669) (lf 12684992669)) (node (lf 48934106587159) (lf 141298384551962) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711983285) (lf 129752305074196) (lf 16711983285) (lf 16711983285)))) (node (node (node (lf 11208302727) (lf 115457138711704186097745982) (lf 1044943972181000218) (lf 11208302727)) (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9298239976024551850036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826911) (lf 1126029660020228204) (lf 1826911) (lf 1826911))) (node (node (lf 774704907479523460) (lf 3522845) (lf 115462277578826) (lf 774704907479523460)) (node (lf 11142328850567662002190) (lf 7600815248872875294748) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306155323595) (lf 9150666037728258162766) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257863) (lf 8781695088973470040072) (lf 15638257863) (lf 15638257863))) (node (node (lf 1243039678521868309) (lf 3539287) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1515703) (lf 8043591150937750011934) (lf 1515703) (lf 1515703)) (node (lf 14027448465) (lf 1157554856002420748) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007368015970476) (lf 7305658328797149446158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 9371873823335123632168) (lf 17114325179) (lf 17114325179)) (node (lf 14967038151) (lf 1157533966891794468) (lf 14967038151) (lf 14967038151)) (node (lf 16711868599) (lf 945838390623027222) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 1188989886728896521) (lf 2105585) (lf 108862657576996) (lf 1188989886728896521)) (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9371846811632964010042) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 675614712641273864) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961593105864873607183) (lf 3424553) (lf 8707773037675025088580) (lf 9961593105864873607183)) (node (lf 7583703087) (lf 7896026204447548293148) (lf 7583703087) (lf 7583703087)) (node (lf 8707800064226900869260) (lf 9372026973210245202010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361843598065704) (lf 945832893064888332) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 7896107270340352737310) (lf 8120639513) (lf 8120639513)) (node (lf 963886882651390098) (lf 1157554856136638478) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140203907735759) (lf 8707773007988211138574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85837127663781805736280076) (lf 1144046259834699888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 8043618180232095678508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885015) (lf 13154656324) (lf 16711885015) (lf 16711885015)) (node (lf 2040041) (lf 7748380190965030502422) (lf 2040041) (lf 2040041)))) (node (node (node (lf 110512261177481) (lf 3326217) (lf 9224263839749136498724) (lf 110512261177481)) (node (lf 128105521160357) (lf 9371765728147973521432) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 9372026955618059157562) (lf 128106595131529) (lf 128106595131529)) (node (lf 1827025) (lf 1125974681820807176) (lf 1827025) (lf 1827025))) (node (node (lf 9346855575561) (lf 3522881) (lf 9346855575561) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 9371864809538799108124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300559) (lf 1157506477221642248) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 130851279847436) (lf 16846266603) (lf 16846266603))) (node (node (lf 118207768879251) (lf 3473785) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 9372026940224896368670) (lf 4094124077) (lf 4094124077)) (node (lf 121510330785989) (lf 738678859641421846) (lf 121510330785989) (lf 121510330785989)) (node (lf 111225898279995991999184944) (lf 1062930883167862804) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86440483642843358226989070) (lf 8043483056850111528976) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 9372080991117006307372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072694811) (lf 15838576673) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 7748542320551616135190) (lf 69827243499579) (lf 69827243499579))))) (node (node (node (node (lf 10000343173) (lf 14020102025499227422780) (lf 14093533210) (lf 10000343173)) (node (lf 1315079681447624741) (lf 9150485859658302554128) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670170696942895236) (lf 7896161322331974303790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241755165) (lf 1157562556476244038) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3277079) (lf 111063828348996) (lf 42334217707533)) (node (lf 130303739076749) (lf 7379409283991684235292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398212802) (lf 8855392030659290234956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906709733) (lf 7748515291257270468616) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3539279) (lf 10134659219) (lf 10134659219)) (node (lf 1482917) (lf 7895963155152276619294) (lf 1482917) (lf 1482917)) (node (lf 5436465225) (lf 141296639623180) (lf 5436465225) (lf 5436465225)) (node (lf 130307900154029) (lf 891790796242763790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84628054252200188107210760) (lf 878288798956634136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 9150422822457658785832) (lf 4228341815) (lf 4228341815)) (node (lf 12617996333166656897046) (lf 2105370) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 15369674933) (lf 7748515297854340235284) (lf 15369674933) (lf 15369674933)))) (node (node (node (lf 13355835527) (lf 17114816703) (lf 1062960569982205978) (lf 13355835527)) (node (lf 161631833489447) (lf 7379400274593406222360) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393151111) (lf 7896107283534492270646) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376087583) (lf 6124958618387998687240) (lf 6376087583) (lf 6376087583))) (node (node (lf 918828892453707908) (lf 3178789) (lf 137452510462026) (lf 918828892453707908)) (node (lf 105015105872015) (lf 8043555121041219354652) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9372062995410194464846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 7453124193896525578252) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564855) (lf 7822239229252087496734) (lf 1564855) (lf 1564855)) (node (lf 16174948553) (lf 1157507577135939598) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574799) (lf 107761669537806) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6107160603) (lf 927851487487967304) (lf 6107160603) (lf 6107160603)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 1777753) (lf 1157562554194542628) (lf 1777753) (lf 1777753)) (node (lf 15503909047) (lf 1125982378402201622) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 92918464454791) (lf 3350935) (lf 129753378816036) (lf 92918464454791)) (node (lf 89464347826477860678565896) (lf 8855193843688383250456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614661) (lf 9371864826031473524794) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587295) (lf 7453160220494521352200) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938927759) (lf 3506477) (lf 8560235117180634153034) (lf 96217938927759)) (node (lf 7583703081) (lf 7600896313666168111132) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 7453223273088327909388) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 7822347315643144585246) (lf 12416622761) (lf 12416622761)) (node (lf 48933972369477) (lf 141297176494100) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203773452463) (lf 675621309711040532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282853224596) (lf 6420151563962208682000) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1564833) (lf 7600977387255553949740) (lf 1564833) (lf 1564833)) (node (lf 14564368537) (lf 17248600134) (lf 14564368537) (lf 14564368537)) (node (lf 16712016057) (lf 115458787917846) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 7379454313395251101828) (lf 3244303) (lf 8781695104366632828964) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 9298059816646293913624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 9371864833728054919240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810641) (lf 7453223270889304653832) (lf 1810641) (lf 1810641))) (node (node (lf 44531361898505) (lf 3227973) (lf 44531361898505) (lf 44531361898505)) (node (lf 12483739828) (lf 7896161312436369653788) (lf 12483739828) (lf 12483739828)) (node (lf 131405532717255) (lf 9127075848) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 7748524300655548481548) (lf 16846250187) (lf 16846250187))) (node (node (lf 100615582834823) (lf 3219847) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 9371720700947792756776) (lf 4094074909) (lf 4094074909)) (node (lf 117112149942421) (lf 10805755926) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122608365592719) (lf 7379409277394614468624) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 8855274920576303972398) (lf 1728707) (lf 1728707)) (node (lf 138003542139083) (lf 15973228654) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163835) (lf 747687700647411738) (lf 139105067163835) (lf 139105067163835))))) (node (node (node (node (lf 11074117765) (lf 16980599005) (lf 16778215450) (lf 11074117765)) (node (lf 160532187676709) (lf 7822347307946563190800) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 9150666020136072118318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353243) (lf 1157562556744679498) (lf 16980353243) (lf 16980353243))) (node (node (lf 95117487743109) (lf 3424537) (lf 130855037943876) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 7895918118056491204636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710733) (lf 9150666036628746534988) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941733) (lf 7453376393276635529224) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 3293523) (lf 14161207443) (lf 14161207443)) (node (lf 12685058197) (lf 9297933719155262193694) (lf 12685058197) (lf 12685058197)) (node (lf 7583965261) (lf 1157516373094875148) (lf 7583965261) (lf 7583965261)) (node (lf 132507057627309) (lf 1071934784021938190) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280490633) (lf 878304192388087836) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 9371846801737359360040) (lf 4228309023) (lf 4228309023)) (node (lf 14564384967) (lf 127554154201114) (lf 14564384967) (lf 14564384967)) (node (lf 136354744402100) (lf 8560199058696801173524) (lf 136354744402100) (lf 136354744402100)))) (node (node (node (lf 7305658333200028598407) (lf 2105473) (lf 1126027458379579418) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 6198817661073102192664) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 9371900852629469298742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523604047) (lf 8781289765007005958152) (lf 8523604047) (lf 8523604047))) (node (node (lf 5301739535) (lf 3309861) (lf 137453047332946) (lf 5301739535)) (node (lf 855780697969049742) (lf 7600842270470639566876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 9298239993616737894484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 7600896314765679738910) (lf 12819292327) (lf 12819292327)) (node (lf 50033618231379) (lf 9529729038) (lf 50033618231379) (lf 50033618231379)) (node (lf 1648386740367253582) (lf 127552879132686) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 15944730714125) (lf 1080973874818842696) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 9150666016837537234984) (lf 516153) (lf 516153)) (node (lf 5973385289) (lf 882796797234806822) (lf 5973385289) (lf 5973385289)) (node (lf 136354878636214) (lf 7453223278585886048278) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 7453367401470543560740) (lf 110512261111943)) (node (lf 128104447402149) (lf 7600842268271616311320) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 8043735281518988918842) (lf 128107132035271) (lf 128107132035271)) (node (lf 778273) (lf 747672307484540936) (lf 778273) (lf 778273))) (node (node (lf 113811198697607) (lf 3424565) (lf 9224416983027188301898) (lf 113811198697607)) (node (lf 11879702673) (lf 8855274910680699322396) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 88520619204628) (lf 52232104534031) (lf 52232104534031)) (node (lf 136904835670185) (lf 8707610877302113878028) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 46734814781461) (lf 10805739540) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017710) (lf 738671705165348884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 34636696870935) (lf 7822104113566684741648) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 8855364991469339918380) (lf 1548449) (lf 1548449)) (node (lf 1794139) (lf 17248632906) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 137449020801046) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 122893) (lf 3457297) (lf 108862791794726) (lf 122893)) (node (lf 8560118009301034107016) (lf 7896161310237346398232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 8855392028460266979400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105561) (lf 91268592222216) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072140) (lf 3162439) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1157533965012746248) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930605) (lf 6051198666989325418510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 7822203205952626606120) (lf 8389107741) (lf 8389107741)) (node (lf 14564368533) (lf 1044923634303172630) (lf 14564368533) (lf 14564368533)) (node (lf 132507057856689) (lf 8781388850795878055956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843072142) (lf 7379472327789397770256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463857270853) (lf 8855337970971087274030) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003407855819) (lf 891820489163980868) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578660539) (lf 945846087204503578) (lf 140204578660539) (lf 140204578660539)))))) (node (node (node (node (node (lf 1204357) (lf 1135045110511911098) (lf 11140382746) (lf 1204357)) (node (lf 270353) (lf 7822239221555506102288) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 7822347324439237607470) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869909) (lf 1157555959272161348) (lf 6241869909) (lf 6241869909))) (node (node (lf 614427) (lf 3227925) (lf 130853024677926) (lf 614427)) (node (lf 11068532865974057410572) (lf 9372080980121890029592) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120410416455883) (lf 9298239987019668127816) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059469) (lf 3342663) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622757) (lf 9372026939125384740892) (lf 12416622757) (lf 12416622757)) (node (lf 8191291231262545068174) (lf 1125988426656464904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329504812) (lf 675618011176157198) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7896026205551489900690) (lf 3383707) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058221) (lf 9371756729744811786280) (lf 12685058221) (lf 12685058221)) (node (lf 8117540287063797563540) (lf 1125988427595989014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007699) (lf 111060607123476) (lf 1007699) (lf 1007699)))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 1062957271447273498) (lf 7231862348606289805445)) (node (lf 1026915284316102788) (lf 9298275985030361579536) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 9371765743541136310324) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353229) (lf 1126027460996972648) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3440925) (lf 129755660517446) (lf 95118293049477)) (node (lf 61026184060967) (lf 9371657643955939688476) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 9372081008709192351820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 9224281838754483224584) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973103861782) (lf 8043564129339985739806) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14027448525) (lf 882794047046451212) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368016167116) (lf 9224110705267177717774) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080612379) (lf 1135014319756378152) (lf 2080612379) (lf 2080612379)) (node (lf 12819325111) (lf 7896134297435675148328) (lf 12819325111) (lf 12819325111)) (node (lf 14430134471) (lf 11007172644) (lf 14430134471) (lf 14430134471)) (node (lf 17114800311) (lf 10066542614) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 40134926082057) (lf 2105599) (lf 8781397866791225835556) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 7822131139562495524888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 7600959380553625829434) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587355) (lf 81372987424776) (lf 17114587355) (lf 17114587355))) (node (node (lf 5301854223) (lf 3260711) (lf 7453376426261984362564) (lf 5301854223)) (node (lf 1071961176664227982) (lf 8043591149838238384156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 9372081014206750490710) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621361844068098120) (lf 738667307118837772) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 9150422816960100646942) (lf 8120639541) (lf 8120639541)) (node (lf 120410819158163) (lf 1157533965415399438) (lf 120410819158163) (lf 120410819158163)) (node (lf 140203907735783) (lf 7748515294555805351950) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 466993) (lf 9372080988917983051816) (lf 466993) (lf 466993)) (node (lf 8120901657) (lf 1157554857747251238) (lf 8120901657) (lf 8120901657)) (node (lf 1693423836756377656) (lf 9224110709665224228886) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 110512261111941) (lf 3227913) (lf 7748524313849688014884) (lf 110512261111941)) (node (lf 97318121808009) (lf 7822239225953552613400) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 9371927876426256826426) (lf 114912455598217) (lf 114912455598217)) (node (lf 106390194915959185433296928) (lf 945830694041632776) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837191354318991) (lf 3440961) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879653521) (lf 8043681221830785957916) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929465358) (lf 1157502079175065608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 115458116829196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252047979033116695) (lf 3408249) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 9150566932148176764958) (lf 16845889723) (lf 16845889723)) (node (lf 119311307530437) (lf 1157554856539291668) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 909808493555564564) (lf 1974385) (lf 1974385))) (node (node (lf 34636696838159) (lf 7379400270195359711248) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9298140892434703007788) (lf 1450145) (lf 1450145)) (node (lf 67626341195803) (lf 15570108449) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 7748524306153106620438) (lf 68727731871803) (lf 68727731871803))))) (node (node (node (node (lf 1597587) (lf 68727732019261) (lf 13153894426) (lf 1597587)) (node (lf 1319057) (lf 7822320286348798918672) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 9150512897748741242926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369941) (lf 1157552660871446598) (lf 8389369941) (lf 8389369941))) (node (node (lf 5167751181) (lf 3162391) (lf 9224281855247157641254) (lf 5167751181)) (node (lf 130304007577741) (lf 6641539521041959993372) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982156300482) (lf 9372081006510169096264) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 7674638256168252850316) (lf 3391821) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 6862945487022662680606) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092016033906830) (lf 725162012774154252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 747675606019424270) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7379535391378320605224) (lf 16980091053) (lf 16980091053)) (node (lf 52232641470535) (lf 270362) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711852213) (lf 130851816718356) (lf 16711852213) (lf 16711852213)))) (node (node (node (lf 13355786375) (lf 14093889002892771967038) (lf 1062958370958917658) (lf 13355786375)) (node (lf 30239724216359) (lf 6198808653873847435288) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 9372026952319524274228) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087639) (lf 1157562559160598638) (lf 6376087639) (lf 6376087639))) (node (node (lf 918820095555379332) (lf 3359007) (lf 127556905664586) (lf 918820095555379332)) (node (lf 97318524477583) (lf 8043537106642709839900) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9298239990318203011150) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 9224416946743304585224) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981059645553180693) (lf 3318163) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12416639143) (lf 6863008537417445982238) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 1157555955514064908) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 7453232281387094294542) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6107144219) (lf 963877534855512118) (lf 6107144219) (lf 6107144219)) (node (lf 12819292335) (lf 7896161319033439420456) (lf 12819292335) (lf 12819292335)) (node (lf 122609976533143) (lf 1157536165915082788) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114652887) (lf 1044917583901573142) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 1188989886728962057) (lf 3187075) (lf 111061680865316) (lf 1188989886728962057)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 8043699252721969889338) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967038111) (lf 6051207670890045292552) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365063) (lf 3457321) (lf 8560235113882099269700) (lf 87420906365063)) (node (lf 3288702993) (lf 8043600157037493141532) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 9372081016405773746266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 1044912086343434252) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 8043681222930297585694) (lf 12416639157) (lf 12416639157)) (node (lf 981901281160872082) (lf 1157555955648282638) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203907735727) (lf 9224281842053018107918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663781805736230924) (lf 1144052856904466556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 8855274919476792344620) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 17248583748) (lf 14564384921) (lf 14564384921)) (node (lf 2040025) (lf 107762206408726) (lf 2040025) (lf 2040025)))) (node (node (node (lf 110512261243017) (lf 3358987) (lf 7748542328248197529636) (lf 110512261243017)) (node (lf 128104447385737) (lf 7379535382582227583000) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 9372080998813587701818) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105567) (lf 90169080578056) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854093) (lf 3547567) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856885) (lf 7896134290838605381660) (lf 12550856885) (lf 12550856885)) (node (lf 131405666967751) (lf 725162012505718792) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 137448349712396) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301511) (lf 3506553) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 14832804051) (lf 747686058896179222) (lf 14832804051) (lf 14832804051)) (node (lf 111225898279995991998988336) (lf 1125981278890573844) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86441664369572614550798350) (lf 9371648630159615164432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1614019) (lf 7379508373079091216430) (lf 1614019) (lf 1614019)) (node (lf 67626072629275) (lf 15839010924) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140459) (lf 8707773012386257649686) (lf 140204713140459) (lf 140204713140459))))) (node (node (node (node (lf 11074084997) (lf 114852675792889672121417788) (lf 15570108442) (lf 11074084997)) (node (lf 1315079681447624741) (lf 9298059812248247402512) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172895966150788) (lf 8855401021365870575662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369885) (lf 1157540566511796298) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3293463) (lf 115461874925636) (lf 42334217805837)) (node (lf 130304812884109) (lf 7526983236581629083676) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 8855419052257054507084) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 8560172030501967134728) (lf 1908965) (lf 1908965))) (node (node (lf 1220755) (lf 3162451) (lf 1220755) (lf 1220755)) (node (lf 1482901) (lf 8043537107742221467678) (lf 1482901) (lf 1482901)) (node (lf 7583965263) (lf 738678858970333196) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823917) (lf 909805195020681230) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84628054252200188107194376) (lf 900827138058944536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 119311441748167) (lf 107762944606234) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555109966036) (lf 7453376399873705295892) (lf 138555109966036) (lf 138555109966036)))) (node (node (node (lf 11208417415) (lf 140204578824383) (lf 1044950569250865178) (lf 11208417415)) (node (lf 161631833538599) (lf 7600761203478323494936) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466157489772093634) (lf 9371846809433940754486) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376054863) (lf 78074452492296) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980976582788) (lf 3195173) (lf 127557442535506) (lf 7527046286980976582788)) (node (lf 131404458746023) (lf 9371720694350722990108) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629963) (lf 9372081009808703979598) (lf 130306960629963) (lf 130306960629963)) (node (lf 1892551) (lf 8559928838321111941132) (lf 1892551) (lf 1892551))) (node (node (lf 117108257235091) (lf 3473761) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282290327) (lf 8043600158137004769310) (lf 12282290327) (lf 12282290327)) (node (lf 14027399313) (lf 88520215707662) (lf 14027399313) (lf 14027399313)) (node (lf 69826572574767) (lf 108861181181966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738740763) (lf 954873085252239432) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9298122875837170237480) (lf 17114325167) (lf 17114325167)) (node (lf 5973401685) (lf 11140382753) (lf 5973401685) (lf 5973401685)) (node (lf 139654621610198) (lf 6125057705276382412822) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 130852890460196) (lf 110510650499207)) (node (lf 97318121824421) (lf 9297915701458217795608) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125765) (lf 8043708259921224646714) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 7748308125674411048968) (lf 778333) (lf 778333))) (node (node (lf 113810124972175) (lf 3522861) (lf 8707809069770579001418) (lf 113810124972175)) (node (lf 7583703057) (lf 7822257242551085383708) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 9372081032898448162936) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803273) (lf 8560027917512914272268) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8043708244528061857822) (lf 12416622745) (lf 12416622745)) (node (lf 48933972369429) (lf 747686058761961492) (lf 48933972369429) (lf 48933972369429)) (node (lf 131407143362735) (lf 6051207677487115059220) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 990895282853224588) (lf 6715299469142098378768) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 8043699245025388494892) (lf 2105535) (lf 2105535)) (node (lf 16711885001) (lf 13556596769) (lf 16711885001) (lf 16711885001)) (node (lf 16712016089) (lf 127553416003606) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 7379454317793297612932) (lf 3375377) (lf 9224416962136467374116) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 9371846792941266337816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8855365006862502707272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105565) (lf 8560027915313891016712) (lf 2105565) (lf 2105565))) (node (node (lf 44531361882121) (lf 3260741) (lf 44531361882121) (lf 44531361882121)) (node (lf 12215287954) (lf 8043735265026314502172) (lf 12215287954) (lf 12215287954)) (node (lf 113813078204559) (lf 10805641224) (lf 113813078204559) (lf 113813078204559)) (node (lf 1126030764565946570) (lf 8707754992490189996044) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 118207768879239) (lf 3375485) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 7379481348182792060968) (lf 8389107765) (lf 8389107765)) (node (lf 14295916693) (lf 17248206870) (lf 14295916693) (lf 14295916693)) (node (lf 132507192074449) (lf 7453223277486374420500) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 855771900802154638) (lf 7822131135164449013776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 9371783754641110941742) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 17248927854) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 11006148634) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 13221601413) (lf 16980598973) (lf 891820483057057818) (lf 13221601413)) (node (lf 99517413531813) (lf 9371873810140984098832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 9298239972726016966702) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 1157552661676752978) (lf 14832853149) (lf 14832853149))) (node (node (lf 112709673787525) (lf 3490073) (lf 137452107808836) (lf 112709673787525)) (node (lf 1062952877965025420) (lf 8043492070646436053020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928820162629) (lf 9298239989218691383372) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676933) (lf 9224263824355973709832) (lf 15906676933) (lf 15906676933))) (node (node (lf 1728659) (lf 3375445) (lf 1728659) (lf 1728659)) (node (lf 12148056213) (lf 6862972508620426952734) (lf 12148056213) (lf 12148056213)) (node (lf 5436448785) (lf 9395511308) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590605) (lf 6125057700878335901710) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7969714099905612644488) (lf 981891931620196380) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341879) (lf 8855355982071061905448) (lf 8523341879) (lf 8523341879)) (node (lf 119311441649815) (lf 141302814277658) (lf 119311441649815) (lf 119311441649815)) (node (lf 138553767657652) (lf 8707773011286746021908) (lf 138553767657652) (lf 138553767657652)))) (node (node (node (lf 1122313) (lf 1056895) (lf 91270471270436) (lf 1122313)) (node (lf 127004935774343) (lf 6420178589958019465240) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 9371909859828724056118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6375989279) (lf 9224011622776840503304) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603766799) (lf 3326245) (lf 129757942218856) (lf 25840603766799)) (node (lf 1071961176731410598) (lf 7895990175650529263644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724033677) (lf 9372026969911710318676) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 6051207673089068548108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339658901) (lf 3178857) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282290327) (lf 7822257243650597011486) (lf 12282290327) (lf 12282290327)) (node (lf 5839167571) (lf 10805690382) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740367253550) (lf 129751902421006) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 33537051025429) (lf 1135017070347386952) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 9298239969427482083368) (lf 516145) (lf 516145)) (node (lf 8120901717) (lf 1157533967026012198) (lf 8120901717) (lf 8120901717)) (node (lf 139653413519542) (lf 7748371183765775745046) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 8560172045895129923620) (lf 92918464454789)) (node (lf 128104984289447) (lf 7895990173451506008088) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906183) (lf 8043744288718243676218) (lf 128107668906183) (lf 128107668906183)) (node (lf 761945) (lf 9127018504) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 3359031) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 9150422815860589019164) (lf 16174686383) (lf 16174686383)) (node (lf 61028197556239) (lf 141300800765985) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063176) (lf 9224119711366920847372) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47832447049751) (lf 3506545) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 8855392005370522796062) (lf 16711622809) (lf 16711622809)) (node (lf 48933972254741) (lf 17248190484) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 747678904554307604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52228882915351) (lf 7895891089861657165840) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 9298086849239174463532) (lf 2105533) (lf 2105533)) (node (lf 67626206978075) (lf 14093533217) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979483) (lf 7305793441184017317910) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 221197) (lf 3490065) (lf 111061815083046) (lf 221197)) (node (lf 1417261) (lf 9298122867041077215256) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8855401035659521736776) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 7231871349203642138632) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072136) (lf 3211591) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638464533) (lf 8855419025868775440412) (lf 31339638464533) (lf 31339638464533)) (node (lf 131406606491847) (lf 1157536164036034568) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129722466349) (lf 6124985643284297842702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 3473789) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107381) (lf 7895990182247599030312) (lf 12685107381) (lf 12685107381)) (node (lf 14832804037) (lf 1157552657650221078) (lf 14832804037) (lf 14832804037)) (node (lf 9445818464107210014928) (lf 91269397528596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1318945) (lf 9371720687753653223440) (lf 1318945) (lf 1318945)) (node (lf 178125984563269) (lf 9150485876150976970798) (lf 178125984563269) (lf 178125984563269)) (node (lf 9224371956933029675210) (lf 1157533969039278148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 138004481663163) (lf 1044925280483049498) (lf 138004481663163) (lf 138004481663163)))))) (node (node (node (node (node (lf 1597573) (lf 1144052309766652090) (lf 891803990382395418) (lf 1597573)) (node (lf 1319071) (lf 9297978747454954586128) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 7896134300734210031662) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241869901) (lf 1157562556342026308) (lf 6241869901) (lf 6241869901))) (node (node (lf 1197998184555724812) (lf 3277077) (lf 137450094542886) (lf 1197998184555724812)) (node (lf 90673421238059478307602444) (lf 6198817663272125448220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129206509478091) (lf 9372026963314640552008) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925349) (lf 108860778528776) (lf 1925349) (lf 1925349))) (node (node (lf 97316510998665) (lf 3457353) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622741) (lf 9372062967922403770396) (lf 12416622741) (lf 12416622741)) (node (lf 8781587041621250719886) (lf 725157614727577612) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1639378441399271468) (lf 82472901722126) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 7896026211044618059816) (lf 12685058205) (lf 12685058205)) (node (lf 1761367) (lf 90170758299674) (lf 1761367) (lf 1761367)) (node (lf 16980582613) (lf 115458653700116) (lf 16980582613) (lf 16980582613)))) (node (node (node (lf 9597689991) (lf 14093889002893577404478) (lf 909835981346619418) (lf 9597689991)) (node (lf 1026919682362613892) (lf 9372062961325334003728) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486189767) (lf 8043618184630142189620) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832738461) (lf 1157562558757945448) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3473693) (lf 130855172161606) (lf 112711552835717)) (node (lf 61027123585063) (lf 6420223628153316507676) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 7896161339924160348238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 8560235080896750436360) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639143) (lf 6862999530218191224862) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 1157532865769537548) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368016167084) (lf 91268994875406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 32437673631771) (lf 900827139535339566) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 8855364989270316662824) (lf 12819325103) (lf 12819325103)) (node (lf 118211661586583) (lf 17248321572) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711999703) (lf 882787994900316182) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 1188972293469110281) (lf 2105597) (lf 9224119724561060380708) (lf 1188972293469110281)) (node (lf 1384489) (lf 8043492068447412797464) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 8043681238323460374586) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967070879) (lf 7453151213295266594824) (lf 14967070879) (lf 14967070879))) (node (node (lf 5301985295) (lf 3309863) (lf 7748542345840383574084) (lf 5301985295)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9150666044325327929434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621361844068098088) (lf 747674506507796492) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 120410953375891) (lf 1157536164438687758) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192058063) (lf 7748542316153569624078) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85837127537679366701088780) (lf 963886881576763476) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 9297978762848117375020) (lf 1056825) (lf 1056825)) (node (lf 14564384981) (lf 1157555957258895398) (lf 14564384981) (lf 14564384981)) (node (lf 13872528070709319761976) (lf 91269531746326) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 92919001391241) (lf 3260681) (lf 8560181053094384680996) (lf 92919001391241)) (node (lf 128104984289445) (lf 7896026202248525037592) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 9150666026733141884986) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827037) (lf 1044909887320178696) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354310790) (lf 3473729) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16174686377) (lf 9371846795140289593372) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 725157614459142152) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052578913616040) (lf 127552744914956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 87421443301523) (lf 3424633) (lf 87421443301523) (lf 87421443301523)) (node (lf 137451705696443) (lf 9298140884738121613342) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368595) (lf 1125988427461771284) (lf 14564368595) (lf 14564368595)) (node (lf 62129856946281) (lf 945837291111399444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52228882882575) (lf 7600761199080276983824) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 9371927868729675431980) (lf 2105521) (lf 2105521)) (node (lf 67626072694859) (lf 15570575464) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833435) (lf 8560181045397803286550) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 106662426886276) (lf 14020102025499227553884) (lf 13288128538) (lf 106662426886276)) (node (lf 1351717) (lf 7896107262643771342864) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9298086850338686091310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820701) (lf 1157554859894734918) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740957921293) (lf 3211543) (lf 8781695105466144456742) (lf 24740957921293)) (node (lf 103915460010125) (lf 6715326497336932417564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053955576194228418) (lf 8855365009061525962828) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925315) (lf 137448081276936) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850312) (lf 3457357) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548469) (lf 7379454321087469649950) (lf 1548469) (lf 1548469)) (node (lf 1712209) (lf 1157507577001721868) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 9529671694) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745439023113) (lf 878285499884830736) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 52232641470487) (lf 1318938) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980418773) (lf 137448886583316) (lf 16980418773) (lf 16980418773)))) (node (node (node (lf 10134610055) (lf 17114816751) (lf 945866977925742618) (lf 10134610055)) (node (lf 1324087980348211239) (lf 6715317487938654404632) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007083520135) (lf 9372080995515052818484) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376087631) (lf 76974940848136) (lf 6376087631) (lf 6376087631))) (node (node (lf 918828891648401540) (lf 3408159) (lf 129755928952906) (lf 918828891648401540)) (node (lf 131403519221927) (lf 9371702679952213475356) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 9372026966613175435342) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958119) (lf 6051171644292049518604) (lf 1958119) (lf 1958119))) (node (node (lf 1243039680132481045) (lf 3375457) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819292327) (lf 7379517371482252951582) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 1157506477624295438) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007367613317292) (lf 8560036925811680657422) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50031738724379) (lf 1144021519950659638) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 8855392010868080934952) (lf 12819292319) (lf 12819292319)) (node (lf 14430036119) (lf 1157552658589745188) (lf 14430036119) (lf 14430036119)) (node (lf 17114652855) (lf 1062931982679490582) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 9740205152083657228297) (lf 3219847) (lf 115459727441956) (lf 9740205152083657228297)) (node (lf 57728185999397) (lf 7379454317788934766616) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 8855355991966666555450) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587343) (lf 82472499068936) (lf 17114587343) (lf 17114587343))) (node (node (lf 96216999387271) (lf 3391789) (lf 7748542346939895201862) (lf 96216999387271)) (node (lf 7583703085) (lf 9297978754052024352796) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 9298276037806919712880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230218758660702340) (lf 3244399) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 981902380672499858) (lf 1125988427059118094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191861423) (lf 8781695092272004923406) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 103914386137229) (lf 5756068777307456864272) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564857) (lf 9371783753541599313964) (lf 1564857) (lf 1564857)) (node (lf 14564368585) (lf 13288128545) (lf 14564368585) (lf 14564368585)) (node (lf 2039993) (lf 108861718052886) (lf 2039993) (lf 2039993)))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 8560199067492894195748) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 8043618169236979400728) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 8855355999663247949896) (lf 128107668906121) (lf 128107668906121)) (node (lf 1826977) (lf 7231862342004387381256) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898509) (lf 3178821) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405011) (lf 8043708243428550230044) (lf 12282405011) (lf 12282405011)) (node (lf 114912858267791) (lf 88519813054472) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 7748515293456293724172) (lf 16846282987) (lf 16846282987))) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107771) (lf 6420241649148895789096) (lf 8389107771) (lf 8389107771)) (node (lf 121510330785941) (lf 1157516373765963798) (lf 121510330785941) (lf 121510330785941)) (node (lf 111225898279995991730552880) (lf 6125057704176870785044) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630403) (lf 7600896323561772761134) (lf 1630403) (lf 1630403)) (node (lf 121510733439179) (lf 17248911468) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140411) (lf 8707809041183276679190) (lf 140204713140411) (lf 140204713140411))))) (node (node (node (node (lf 13221568645) (lf 14020102025498287898684) (lf 15838576666) (lf 13221568645)) (node (lf 160531650773029) (lf 9298077826646756917264) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 9150548926545760272430) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 1157552661139882058) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887797121271134814221) (lf 3326231) (lf 127556503011396) (lf 9887797121271134814221)) (node (lf 846773498580074636) (lf 7600770212876601507868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 9298140910026889052236) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241477) (lf 8781532959386884407304) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3195219) (lf 14161191059) (lf 14161191059)) (node (lf 12416622757) (lf 6862963501421172195358) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 1157515273583230988) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091597) (lf 945833992576516110) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84122774184073) (lf 981891931351760920) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 7822320299542938452008) (lf 4228341791) (lf 4228341791)) (node (lf 14564384979) (lf 115459526115354) (lf 14564384979) (lf 14564384979)) (node (lf 138555109966004) (lf 9224263830953043476500) (lf 138555109966004) (lf 138555109966004)))) (node (node (node (lf 13355901063) (lf 17114718431) (lf 1062964968028782618) (lf 13355901063)) (node (lf 100617059377319) (lf 7895909108658213191704) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 9371864823832450269238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604055) (lf 7453124191697502322696) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171471) (lf 3227941) (lf 129756465823826) (lf 1171471)) (node (lf 131403384938639) (lf 6715398554930970476572) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849485) (lf 9298122900026426048596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892519) (lf 5534689831825006821388) (lf 1892519) (lf 1892519))) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499303) (lf 9297978755151535980574) (lf 1499303) (lf 1499303)) (node (lf 16174948497) (lf 738678859104550926) (lf 16174948497) (lf 16174948497)) (node (lf 62129856700463) (lf 111060204470286) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 17114325151) (lf 9371909852132142661672) (lf 17114325151) (lf 17114325151)) (node (lf 8120901719) (lf 11141390374) (lf 8120901719) (lf 8120901719)) (node (lf 139654621610166) (lf 90170020102166) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 137449960325156) (lf 92919001325703)) (node (lf 101716168335525) (lf 7379472332187444281368) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 8855364999165921312826) (lf 128106595147973) (lf 128106595147973)) (node (lf 778329) (lf 8559964864919107715080) (lf 778329) (lf 778329))) (node (node (lf 113811198713999) (lf 3522863) (lf 8707908148962381332554) (lf 113811198713999)) (node (lf 11879702701) (lf 7896044218846057807900) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 141296371245064) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803241) (lf 8781388846397831544844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 30238650343447) (lf 3441009) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 8855364983772758523934) (lf 16711622837) (lf 16711622837)) (node (lf 51132995625029) (lf 1157516373631746068) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773255855) (lf 82473304375316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8117414157133615890572) (lf 7379382255796850196496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548473) (lf 8855355984270085161004) (lf 1548473) (lf 1548473)) (node (lf 14564270233) (lf 13557309514) (lf 14564270233) (lf 14564270233)) (node (lf 16712016057) (lf 129752439291926) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 7379454317793767399558) (lf 3408145) (lf 9224443983734231646244) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 9371864807339775852568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9150512912042392404040) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1810593) (lf 8707601867903835865096) (lf 1810593) (lf 1810593))) (node (node (lf 44533509398537) (lf 3293509) (lf 44533509398537) (lf 44533509398537)) (node (lf 12483723410) (lf 8043744272225569259548) (lf 12483723410) (lf 12483723410)) (node (lf 131406606491851) (lf 882794046778015752) (lf 131406606491851) (lf 131406606491851)) (node (lf 1941613) (lf 8560199054298754662412) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 3391869) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 7527055300772736909352) (lf 4094009373) (lf 4094009373)) (node (lf 14564368581) (lf 882794047717539862) (lf 14564368581) (lf 14564368581)) (node (lf 132507191877809) (lf 8560027921910960783380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581619609750) (lf 8043492064049366286352) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 46734412161093) (lf 7600959373956556062766) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356819) (lf 16778215457) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791643) (lf 882795691481792538) (lf 140204578791643) (lf 140204578791643))))) (node (node (node (node (lf 11074183301) (lf 16980484317) (lf 909834881834975258) (lf 11074183301)) (node (lf 99517145063557) (lf 9371900831738748370960) (lf 99517145063557) (lf 99517145063557)) (node (lf 179225630408775) (lf 9372026949020989390894) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832804045) (lf 1157555960211685458) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293082253) (lf 3522841) (lf 111063962566726) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 8855148809891132719132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59929625468997) (lf 9372026965513663807564) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676901) (lf 7748542312855034740744) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7600842271570151194654) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 10805673996) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 90169483231246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7969822190145161576596) (lf 878304192522305566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 9298077839840896450600) (lf 4228243487) (lf 4228243487)) (node (lf 14564384919) (lf 141303082745882) (lf 14564384919) (lf 14564384919)) (node (lf 1135043460841767092) (lf 8707809040083765051412) (lf 1135043460841767092) (lf 1135043460841767092)))) (node (node (node (lf 22541666230281) (lf 1056893) (lf 7231871364596804927524) (lf 22541666230281)) (node (lf 1035927981531660455) (lf 6862900447727854010392) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 666607513386516488) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789811215) (lf 3162407) (lf 137454523727976) (lf 43432789811215)) (node (lf 1071953480082833550) (lf 8043564128240474112028) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306155323533) (lf 9372081013107238862932) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642281) (lf 82472767504396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525703317) (lf 3211625) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 7896044219945569435678) (lf 3825655833) (lf 3825655833)) (node (lf 1522266157846528083) (lf 17248141326) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1648379043718479918) (lf 130851414065166) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 51129237069845) (lf 1144026468625399884) (lf 51129237069845) (lf 51129237069845)) (node (lf 516129) (lf 9372026945722454507560) (lf 516129) (lf 516129)) (node (lf 5973385241) (lf 1157536166049300518) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 8560027923010472411158) (lf 2039929) (lf 2039929)))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 8781532974780047196196) (lf 110510650499205)) (node (lf 101716168335497) (lf 7379508360984463310872) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 8855419042361449857082) (lf 119310502125705) (lf 119310502125705)) (node (lf 761937) (lf 882780298318921736) (lf 761937) (lf 761937))) (node (node (lf 783713206245908614) (lf 3350935) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686313) (lf 9297996768450533867548) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330887) (lf 141303082745889) (lf 61029271330887) (lf 61029271330887)) (node (lf 9150666052579048063144) (lf 107761535320076) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1252030385236410391) (lf 3539313) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624059232283) (lf 8043744273325080887326) (lf 67624059232283) (lf 67624059232283)) (node (lf 51132995510293) (lf 1157532866306408468) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 9932324884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 34636696870927) (lf 5829873768000938803216) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 7896161321232462676012) (lf 1515697) (lf 1515697)) (node (lf 52232909905995) (lf 14094180434) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827377979451) (lf 7453367393773962166294) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 614413) (lf 3522833) (lf 115459861659686) (lf 614413)) (node (lf 59926672416805) (lf 9371909843336049639448) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 9298122893429356281928) (lf 5302231115) (lf 5302231115)) (node (lf 2105553) (lf 7305658325498614562824) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849055752) (lf 3227975) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 33538661720085) (lf 9150566931048665137180) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 1157552656710696968) (lf 122609439662223) (lf 122609439662223)) (node (lf 68726792233005) (lf 81373390077966) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 3506557) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107373) (lf 8855220874082240544808) (lf 12685107373) (lf 12685107373)) (node (lf 121510330671253) (lf 1062938032812687382) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107209818288) (lf 8560036929110215540756) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 270367) (lf 7822203192758487072784) (lf 270367) (lf 270367)) (node (lf 178126521434181) (lf 9371846805035894243374) (lf 178126521434181) (lf 178126521434181)) (node (lf 999920078253867210) (lf 1157536168062566468) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1144052860663447770) (lf 1062939679260966938) (lf 1144052860663447770) (lf 1144052860663447770)))))) (node (node (node (node (node (lf 1204359) (lf 2072701) (lf 1071947978161569818) (lf 1204359)) (node (lf 1319069) (lf 9371765723749927010320) (lf 1319069) (lf 1319069)) (node (lf 117111747289221) (lf 8043708253324154880046) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369947) (lf 1157536168196784198) (lf 8389369947) (lf 8389369947))) (node (node (lf 1155085) (lf 3293461) (lf 7748515307749944885286) (lf 1155085)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 9298276015816687157320) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876163) (lf 111059801817096) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3490121) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515701) (lf 9372080982320913285148) (lf 1515701) (lf 1515701)) (node (lf 8781650092566125297806) (lf 725160913262510092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 7453160223793056235534) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091061) (lf 9297978760649094119464) (lf 16980091061) (lf 16980091061)) (node (lf 48934106587207) (lf 91270269943834) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582581) (lf 127553281785876) (lf 16980582581) (lf 16980582581)))) (node (node (node (lf 10134560903) (lf 14093889002893577273406) (lf 945864778902454298) (lf 10134560903)) (node (lf 1026919682631049348) (lf 9372080975723843518480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113812943986823) (lf 8855355988668131672116) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353181) (lf 1157555961956515948) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3490077) (lf 137452242026566) (lf 112711552966797)) (node (lf 61026049777679) (lf 7379454319987958022172) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 8855419053356566134862) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908967) (lf 8707809033486695284744) (lf 1908967) (lf 1908967))) (node (node (lf 1243022086335823893) (lf 3424599) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639127) (lf 7379508364282998194206) (lf 12416639127) (lf 12416639127)) (node (lf 16174948559) (lf 1157552656979132428) (lf 16174948559) (lf 16174948559)) (node (lf 8855504637150434525356) (lf 7231871352502177021966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50029859676187) (lf 963877534318641198) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9150512894450206359592) (lf 12819325087) (lf 12819325087)) (node (lf 14430134423) (lf 882795697723179044) (lf 14430134423) (lf 14430134423)) (node (lf 16711999671) (lf 891795194289274902) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 1188989885655154697) (lf 2105593) (lf 107763145932836) (lf 1188989885655154697)) (node (lf 22542605918217) (lf 9297870665461944008728) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 8855337977568157040698) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 8559955857719852957704) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3326247) (lf 8560199085085080240196) (lf 43433863667727)) (node (lf 3288719377) (lf 7379517370382741323804) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 9298239996915272777818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551554600) (lf 9395453964) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117110136283269) (lf 3244397) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 981902380739748034) (lf 1157552657113350158) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192058031) (lf 8560199055398266290190) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 401441) (lf 9371765739143089799212) (lf 401441) (lf 401441)) (node (lf 14564384969) (lf 13153894433) (lf 14564384969) (lf 14564384969)) (node (lf 13872528070709319761976) (lf 7453232285785140805654) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 110511187435657) (lf 3293449) (lf 8781541981979301953572) (lf 110511187435657)) (node (lf 101716168319113) (lf 9297978751853001097240) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 9298239979323086733370) (lf 119310502109321) (lf 119310502109321)) (node (lf 1827033) (lf 1062924286098096136) (lf 1827033) (lf 1827033))) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8043699236229295472668) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967755) (lf 1157503178686709768) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 119311307530389) (lf 141297310711830) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946257) (lf 1044916484389945364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 52231030431767) (lf 7822122127965194256400) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 50033349713947) (lf 17248878696) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523833403) (lf 9224263832052555104278) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 9463472261) (lf 14020102025499227553852) (lf 13556596762) (lf 9463472261)) (node (lf 29140078370853) (lf 8043681215233716191248) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9371873826633658515502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369933) (lf 1157555959406379078) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143965709) (lf 3227927) (lf 108864805060676) (lf 42333143965709)) (node (lf 130304812884133) (lf 6862900449926877265948) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173263995074) (lf 9298086866831360507980) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 128658297356482) (lf 7453367386077380771848) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 7674638256168252833928) (lf 3490125) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148056213) (lf 7822176178857304195102) (lf 12148056213) (lf 12148056213)) (node (lf 5436465229) (lf 88520081489932) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 882783596853805070) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054252200188107210772) (lf 900827137522073616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 47834326425623) (lf 1056794) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980287669) (lf 7453367392674450538516) (lf 16980287669) (lf 16980287669)))) (node (node (node (lf 11208351879) (lf 17114816735) (lf 1044946171204288538) (lf 11208351879)) (node (lf 161631296618535) (lf 6862891440528599253016) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023109831) (lf 8043618185729653817398) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523604059) (lf 6051171642093026263048) (lf 8523604059) (lf 8523604059))) (node (node (lf 918828892453732493) (lf 3522847) (lf 130855440597066) (lf 918828892453732493)) (node (lf 131403519221903) (lf 7379472334386467536924) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 9298276019115222040654) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 78074720927756) (lf 16040911047) (lf 16040911047))) (node (node (lf 1243039680132513813) (lf 3408225) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292311) (lf 7600878300367170224158) (lf 12819292311) (lf 12819292311)) (node (lf 14027432081) (lf 725162012908371982) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 8781397854696597929998) (lf 1957999) (lf 1957999))) (node (node (lf 3959676955) (lf 981891933633462330) (lf 3959676955) (lf 3959676955)) (node (lf 17114325175) (lf 9371900844932887904296) (lf 17114325175) (lf 17114325175)) (node (lf 8191327264458147414166) (lf 1157554857613033508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114521783) (lf 1071939182068449302) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 127554355527716) (lf 84122371432583)) (node (lf 57727112224777) (lf 7895963151853741735960) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 9298077849736501100602) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14966972575) (lf 7305586267904576503816) (lf 14966972575) (lf 14966972575))) (node (node (lf 113809185431687) (lf 3457325) (lf 8560199086184591867974) (lf 113809185431687)) (node (lf 3288670225) (lf 9371765730346996776988) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 9372063014101892137072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899561) (lf 7305649320498383061004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 9371864810638310735902) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 1157562552718147598) (lf 1744981) (lf 1744981)) (node (lf 140203773485263) (lf 9224416950041839468558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 990879889489035404) (lf 5829855753602429288464) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564849) (lf 7527172396562072010796) (lf 1564849) (lf 1564849)) (node (lf 16711885013) (lf 13288874054) (lf 16711885013) (lf 16711885013)) (node (lf 16712016089) (lf 111060741341206) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 7379382255801213173892) (lf 3211535) (lf 8560235096289913225252) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 8855337958876459368472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 9298077857433082495048) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810649) (lf 7305649318299359805448) (lf 1810649) (lf 1810649))) (node (node (lf 26939175854089) (lf 3195205) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550840467) (lf 9298086840443081441308) (lf 12550840467) (lf 12550840467)) (node (lf 122609439695047) (lf 738678858701897736) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040943819) (lf 7453376395475658784780) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 8855211866882985787432) (lf 4094074925) (lf 4094074925)) (node (lf 14295916741) (lf 10066599958) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279994892218925104) (lf 90169885884436) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 105014031999119) (lf 6862900443329807499280) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 8043618181331607306286) (lf 1663171) (lf 1663171)) (node (lf 138003542139091) (lf 15972810785) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067163867) (lf 8707908120375079010326) (lf 139105067163867) (lf 139105067163867))))) (node (node (node (node (lf 10000375941) (lf 16980599021) (lf 15972810778) (lf 10000375941)) (node (lf 160532187643941) (lf 9371864802941729341456) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 9371909855430677545006) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 1157555959674814538) (lf 14832853197) (lf 14832853197))) (node (node (lf 86321394720901) (lf 3408153) (lf 129755526299716) (lf 86321394720901)) (node (lf 1062952877965025444) (lf 7822131141761518780444) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 42336231399437) (lf 9371927886321861476428) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241445) (lf 9224254817156718952456) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237139) (lf 3277139) (lf 1237139) (lf 1237139)) (node (lf 12685058213) (lf 8043555122140730982430) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 747686058225090572) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091565) (lf 1044913185855062030) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119307280507017) (lf 878288799225069596) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341883) (lf 8855337967672552390696) (lf 8523341883) (lf 8523341883)) (node (lf 119311441748119) (lf 141301337702426) (lf 119311441748119) (lf 119311441748119)) (node (lf 138555109834932) (lf 7748542319452104507412) (lf 138555109834932) (lf 138555109834932)))) (node (node (node (lf 13356032135) (lf 9445881521099197104318) (lf 1062977062656868378) (lf 13356032135)) (node (lf 96218610196615) (lf 8043483061248158040088) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 9371873831031705026614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376054815) (lf 8559928836122088685576) (lf 6376054815) (lf 6376054815))) (node (node (lf 2080514063) (lf 3260709) (lf 130855977467986) (lf 2080514063)) (node (lf 131404458745999) (lf 7379481341585722294300) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 9371909876321398472788) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 666609712409772044) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499287) (lf 9371765731446508404766) (lf 1499287) (lf 1499287)) (node (lf 1728595) (lf 1157516373229092878) (lf 1728595) (lf 1728595)) (node (lf 69826438094895) (lf 115458251046926) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286173) (lf 981894683016511560) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8855419032465845207080) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 17248337958) (lf 5973401625) (lf 5973401625)) (node (lf 139654621479094) (lf 7231862349700968775702) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 7305793448880598712356) (lf 110511187370119)) (node (lf 92919941079177) (lf 7895981166252251250712) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 9371873833230728282170) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 738665108095582216) (lf 778321) (lf 778321))) (node (node (lf 113810124955783) (lf 3391797) (lf 8781695125257353756746) (lf 113810124955783)) (node (lf 11879702697) (lf 8043618171436002656284) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330891) (lf 88520082333708) (lf 61029271330891) (lf 61029271330891)) (node (lf 132506789159081) (lf 91268860657676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 9371873817837565493278) (lf 12416524441) (lf 12416524441)) (node (lf 51132995624981) (lf 9932382228) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372026984762366017742) (lf 7453160227091591118868) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 17044242358287) (lf 7600743184681767469072) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 9371864818334892130348) (lf 1548465) (lf 1548465)) (node (lf 16711884953) (lf 13557047370) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 130851950936086) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7379454317793767399556) (lf 3440913) (lf 107763280150566) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 7896134288639582126104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 9371873840927309676616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777873) (lf 8781388844198808289288) (lf 1777873) (lf 1777873))) (node (node (lf 82208726765350394861289480) (lf 3342661) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12483739794) (lf 9298122869240100470812) (lf 12483739794) (lf 12483739794)) (node (lf 122609439694991) (lf 1157532865501102088) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930637) (lf 9224281840953506480140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 7600842277067709333544) (lf 8389107757) (lf 8389107757)) (node (lf 119311307415701) (lf 1157536164975558678) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 8707601874500905631764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581619609742) (lf 6420223621556246741008) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 7896107279136445759534) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 17249026170) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578791611) (lf 891802890870751258) (lf 140204578791611) (lf 140204578791611))))) (node (node (node (node (lf 13221666949) (lf 16980484285) (lf 945863679390810138) (lf 13221666949)) (node (lf 99517413499013) (lf 9298122862643030704144) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279687) (lf 9298276001523035996206) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353237) (lf 1157554862176436328) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479126669) (lf 3375389) (lf 115462009143366) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 9150296715071022415900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 9298276018015710412876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876165) (lf 8560199052099731406856) (lf 1876165) (lf 1876165))) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 9396297740) (lf 5436416017) (lf 5436416017)) (node (lf 130307497500845) (lf 7453223274187839537166) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161576584) (lf 981891931754414110) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 9371864816135868874792) (lf 8523341871) (lf 8523341871)) (node (lf 14967038163) (lf 141304022384666) (lf 14967038163) (lf 14967038163)) (node (lf 17114800359) (lf 738672804676976662) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 40133852274697) (lf 1056889) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 1035923583082487942) (lf 7379409281792660979736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964805) (lf 9372062982216054931510) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070935) (lf 6051198663690790535176) (lf 14967070935) (lf 14967070935))) (node (node (lf 43433863553039) (lf 3211559) (lf 137454792163436) (lf 43433863553039)) (node (lf 1071961176731410574) (lf 9297942725255005323292) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306960629957) (lf 9150666042126304673878) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 7305586270103599759372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190661) (lf 3309929) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639543) (lf 8043618172535514284062) (lf 8120639543) (lf 8120639543)) (node (lf 120410953392339) (lf 882794047180668942) (lf 120410953392339) (lf 120410953392339)) (node (lf 1648386740299874350) (lf 137448483930126) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 33537051025421) (lf 954876383787122766) (lf 33537051025421) (lf 33537051025421)) (node (lf 499769) (lf 9298275998224501112872) (lf 499769) (lf 499769)) (node (lf 8120901705) (lf 1157540564095877158) (lf 8120901705) (lf 8120901705)) (node (lf 1693423836756508760) (lf 8707601875600417259542) (lf 1693423836756508760) (lf 1693423836756508760)))) (node (node (node (lf 92919001325701) (lf 3178761) (lf 9224254832549881741348) (lf 92919001325701)) (node (lf 128105521160359) (lf 7379517368183718068248) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 9150566947541339553850) (lf 128106595147913) (lf 128106595147913)) (node (lf 729169) (lf 891787497707880456) (lf 729169) (lf 729169))) (node (node (lf 927828394321764486) (lf 3375425) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686289) (lf 9371783744745506291740) (lf 11879686289) (lf 11879686289)) (node (lf 61028197523471) (lf 137449759055994) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 108861046964236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047977422454807) (lf 3252619) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450011) (lf 9298122870339612098590) (lf 67624193450011) (lf 67624193450011)) (node (lf 12544200349672429731860) (lf 909815645347594260) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372026984762097385646) (lf 882786895388688404) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52228882915343) (lf 6420169578360718196752) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9298122878036193493036) (lf 1515681) (lf 1515681)) (node (lf 52232909905947) (lf 14093918290) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389615707) (lf 7748515298953851863062) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 221199) (lf 3178773) (lf 127554489745446) (lf 221199)) (node (lf 59927477723173) (lf 9372026936926361485336) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107553867) (lf 9371909869724328706120) (lf 6107553867) (lf 6107553867)) (node (lf 1712289) (lf 8560036922513145774088) (lf 1712289) (lf 1712289))) (node (node (lf 79724190736521) (lf 3260743) (lf 79724190736521) (lf 79724190736521)) (node (lf 1387141674337476628) (lf 9298140883638609985564) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 131405532684431) (lf 1157554855733985288) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868428) (lf 8559955861018387841038) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 6715326495144419672198) (lf 3539325) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107357) (lf 9150368779262130241576) (lf 12685107357) (lf 12685107357)) (node (lf 14832803989) (lf 1157554856673509398) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464106941382832) (lf 107762072190996) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 270365) (lf 7895990169053459496976) (lf 270365) (lf 270365)) (node (lf 178126521466949) (lf 8855355985369596788782) (lf 178126521466949) (lf 178126521466949)) (node (lf 1126021967399051474) (lf 1157552660737228868) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1144052860663447738) (lf 1071946878649925658) (lf 1144052860663447738) (lf 1144052860663447738)))))))
set_option maxRecDepth 524288 in
private def p34750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a464c67d07ce0f948f84429907221144218c41108e30fc8f3853723d22e241a391ef07ee30e44248c3d05a2476c39186f5135a19f433c865f0b6a16fc3b78c3b1866255420088550d1e23242148251007611c28f9c843109230f41688847187e0d1c42291db0e461c948f386f5107219f41f383e512ca25a442a885712aa232c3b782510a4200ec50391f18142043a8f7c5bb0c161f1c8f6c55f2306258a1fbd1e9109221148ed87230e4a09ec8f3884318720fdc2b98d60a3d747ac1ff43f7908630e44238493108a2124372843d08020fdc6aec2f90f290fde1fb910d1ab90fde1fb91eb91ee447c10c51e9909221148ed872309261c9413d91e7108626b442382450f261e54347854f0ade0be410d86a7042121468938230842336b46ff8851042123d645c88bb925623d2428c8bb10a20ffa8f3d1db1086211c61f8849187a26b4422867d0cf21ae435e86bb171230cc34c87250e461e4c8ef840108dd47963b580b50e5e0afa8f1c8d912ce25e244ec85b113947860ea8acea3bf211c42283e507c21a3c3ca86b723bb086c13851db908e1a2442187b4a3b31a14423884523af0c6c3ca51d58b021e4a8e9cc370c762cda3afc4010f251d763af86890eb9474633c83e707c2067401381a0a39f19cc1f383db03a547363509108a3971ab43ab51c98d5e10ea8e3c67d0cf2006c0078478a38b01248e1c8bd10bf25bc42f5121918e448420f50fd87e243f28e0c5a5087546fe421864d0d0146f616e821b04dd10ee1f6843aa35f14ac8d74d159a2a09da8c9c66b1086464a8ddc3d30cd607da38dc71b0d1d46e63318827130224b209ac385040e04d40e851b787e216ba68ac2dd1a2a09d28dac20706fe0e8c1f451b3817e02f451d51b185aa0a6a8d7c40108e1465e1f585250c8246948cb8681090617342094781909214c43c04d25846e09ba691cd231a4a0fa28d6c66b0cda0fa28d5c4010c3a131a8d4c6cd0da21a3a8d3c8490f01469630a86170825296652080bb14b1468e47083c8a3431d9439e519f82b629828cbc525232e1a028cec4830995466e1f58410a2ff209c8bf83c8a333086c13c519788a6140a8cac3ed084e00328c9c5030a121bbc3ac519190b624e28c7c7c5231b21544b248cd92ee23328c5c237057146263498412a30f1bbc3475185840e189405381d2a30725dc48e493590b224d433151818c1e1bf414284a511a2243e49b890ea2ff237c4c0c983130145f624185fc911b25c4446517b84ee00dc23b517990a6258c3e151778d2a1042196c363065a0bc28bac6b70d1d45ce374872aa2e31ad43474d158d42089a689cd151a260fa28b7c2dd0706086c14a516d8412456c33c83e8a2d7259c46c51698d221a3a8b3c38305ba0fa26aac6e90d1d354e6a98d5507d136d632285fc912336d46db83e8909f224442788ff083d45963769152a2c70fc42b7854aa2c30c441784d5b9ab2356c1f4515f8d3e1a3a8aec31105e5456e104819ea2b308141d381f2a2af00e400651558dda45428a9c6af0d1d4546356868e90e323042c6c95f10e116262c685890cc5453e2b9854aa29b20b435687baa2971bb4347443387da10ca415c83b105545264bb88a0a28f0f244ab895911c945161f584550865450e350868ea283044c0064925930624924a1c96f128544fe18d8226a27b230c89dc94f112144e64248845108632cc3998caaa26f0a9c69e51358ce619ac08d85fea2670f941e986ef057544c633e8673004e003400a912d801e133a5c8c3e507b6008400d829e971f21244238b9117161aec5c749138452212442183e507a6244c376912d0eae1d6415c84f922054416882841ca25f24ac480512d8d5a244a895c02501bd44a610b9127a21e22f248ac849108e2452428c85111ed449642888c6a247231c210912190a2240a437c97110dd445e42488470db61b7421e8245083a08bc882c90112562312872c015001932fe00e800c922b1afc3608cbe91f723ec4b889149213257c4844913908a210c88287fd222e244c8728df2a23f214445d50e58ce619ac2fe86930d321a841ed83e5052e08a41e982bb1bda379c1f083e5045209c43b290e5109221144218b7d17762ef45b787370dfa2e942418b9a9227244c339866b222e17f41f791050d1d244e88b89131bc1438e1f7801b0962104a489d105108a210c3ff86830ce619ac88b85fd0bb22124423867907ce0f941ed87930f2a4424189854f05f207442c1911f052a1c946d290e31a4237b44898281109622c410c511f909221141f283db003612c4391829701614476880891290ff25bc43f49199256246248bc94f122d446e088800ca2330a9c11951178bf2440a88ac01b0019444e3418849108e19f433c86a908e21b92888c56f0f25443e4b788b0a21b211c42285730f25442e07f802501c14426423884506221e52883c03100192ee6424884710862f045dc873316fd441637891039bb2020c6c8510192de23b287fc8471086168c3d950fd8ade104a87dc11b05ed43e608b90f7805a003287ac025001943ce24a83fea1e3211c4228794a1df0bac3ca50ed92e223ea875c3370b5d43a62d2854c998f1bec37e8cc6917f25c445f50e789a61082872cde704923692871d0e10b0a14f2870c847108a210c3db87b305d61a0c3ca50df866a437635a87b4a1b719f433c842308dd) (ReplayFast.packedGroup 6 0x6848ad811d022215841f984cf08e202948fa43f79086211c61f8849187a04fc5c486bd0786387c116c693109904fe0f3803b0786210c42388450cfa19e433983e707ca0f841ed813f045a1ae423c82790802100c61c879d0636358c0d08a6902420fda116c13f078619f43398e1f0da22134200822d099d213642388450f2508b61e1813f1c3e1b4436682450926079c01d843d108626b433e86790ce60f9c1f0854f080246bc70084c507f223b4477884b109a22f4430822d04a2358c0d0858314d206343478d7f090a4702128c843108e30fc4228c41135a20e400b91e7001a04e409b8c23159e0d0c8f4422d83ce10f41e18843006200dc21380491a92370c61b80bf045904fe0f3803b0786210c4248c3d108a310433e86790ce61be409f8bc71192281c12884cf08f211c404380a5014e1ae456790db1872135c8f3c1e70076210c4238c3f135a19e41f383e10b6a170c61d8a6908560684099800c89af21144218c4106f2184c4248c3d0a420b4c1018847187e20e41f384d6a1b721144218c4106f2184c4248c3d0a420b4c1018847187e20e41f385bb09af1f1c4b1896510a6215445088771262072407c866303be02d48dd8b3684a3210c4248c3d108a310437c8bc7027e079c01d8847187e20e433c867307ce0f841ed83f3080230e42dd860b04a21ae43e3896310a624742b0811d034229a409091f284a321144218c410802211c2018849187a079c01d86f9178e0f941f091e704f1079e1e18843108e30fc4248c3d108a310433e867907ca0f8412886b90d7a2e240f38cff08f209e437c86f70d462f1c61a821b08021e720f3c843109230f44238c3f04a21af45c486b9108a310441c91fb00d601a45348a070402170c29081e7186a183c37b8769010e03f443a887910f6214c42b8859121624cc4ad84a50946198c3b583f309ae30dc86d87b68ed3210c4248c3d108a310437b83c31a52023c8fb41e79086212461e8847187e094435e8b8900d2281c0358a6923fe47ec1e1867d0ce6079c267840108061da48f88bc7011a47de8e78acea3e3210c4248c3d108e30fc35e8b89078621141f283db053e479e10d879c8ed321144218c41108e0f0c4248c3d07ca0f6c69486f90f3a2f1c10d829e83cf210c4248c3d0a42211c61f85c3040219cc1f383db010e03f443b887910aa215c44c88e51266064c0c8811d03ce0fde0e88ace83cf054c4228843188220e433583e707a6184c1bc86630792079c0fa8b3684a30f0c4218847187e212461e8845188226b433e86790ce60f9c1f087690df21bdc5e38c35027e09448f884cf010e02840538a07159e080c169861306f20fdc43a8853114207240e5811d23ce160c2da85c3187629a42a091f723fb44c40ce413f9086212461e884518821be45e38847187e26b433c83e707c20d1c1a4834323fe2e245348c23237a06848ad813f1c1b00cc88d4251908e21141288cfd11971a4c3c942519086211c61f8c390b76211462088390f8e25a442b88cb12ca215443b8849187a1da437b8c350df22f1c1e1867d0ce60f941ed91fb07ee133c14f8403041a09443ce821b17110fde04380a1140e080c1fb47698786210c4238c3f109230f441c8cff1c3e117c23491fb0ed2255442a896523fe383461c85bb0f8d38364218847187e0f0c67f91ff1c3e117c2348e011c1a10f42a791fd0b6a481620f920387fa480688088f8a3ff0d1c1a48b8900d629a28fec3c319fe387c22f84691086212461e91fb0ed2255442a8965108e30fc41c87c68ed30f0c4218849187a20e433e86730cd61dbc3b485190a2614843978c35186e281c26780ff0a1147ee16882d3171201a450351f7908626b433e867907ce0f840d0915b08e2050409991f5806a00328f8c3c31086212461e88451882100461a86f719fe11a470f51e78786210c4238c3f109230f44228c41107219f433983e707b604740e88acf0f8e47a40dc89650df21bdc42a8bc7186a21dc26780a1140e476e16983f78a4203f21e1c69923b6210c4238c3f1092211433c86730e460fdc1e185bb0b7e170c61c8c3314d210042c181430f290f0e8f8811d23ce1bd44218847187e212461e8845188220e433e83e707ca47d456781ff0c260de48f4881507860d1c1a4897512fa2e24534885310b2254c453876f0396147429080871866281c035810ea3eb47c408e8849108a476c391872523ce1bd44218847187e30f441c91f50f8e258c4b2896b10a6215442c897512aa226c8fb8a690402064c01d88c9140e47e616985210edd47de4228843188220e409e813b1872308c3058373102947d61a4834314d204ec61151f1909221148ed87230e4a210c33983e707b647c48f9cacf014e07528f8d1e70dea210c4238c3f109230f44228c41107219e41f383e10c260de440a91e912ea0f0c1a3834910a62e24534895303421dbc035851d186547a61bc86130f8e20548f0c963085325dc4ba43f7909221148ed87230e4a479c37a8843108e30fc61e8c41107219cc1f383db23d22e241a382d107ee047421487c712c62594429885512ea25543b7865d0a422054503837901424782214c3f7023a210c4238c3f135a19e41f383e10b6a16ec2df85c3187630e46198a690a8206848e8806100190fde4218847187e47a45c483470a6e21148f38c41107247bc1fb91f30852)) (q (ReplayFast.packedGroup 6 0x1a4c3ca879305f2153c04c824518823804234840e98830ffc5cfc8f5042d02660598a170d26211c422879506261e4c04c8097108626f442486790ce61b8c2348b4f8b062ba608d800c94eb212442386ab04c21b7250bc099012e210c4de83f511da33fc04c8097108626f41f283e107b60f4c6bf916d14ea063400681131ac502665748099006600bc50b409991da33fc8e68daf10860f941f08098942f02cc35c88491086327433e83e507ce043450b82d3107214843b7895510aa25944238ca107c20f6c1e9916d14ea170c1a487c695d323b4421866b07ce0f4c01380251afe35240fc8b4f03ae367204cc26f1b86091c5cf4097816647344768843108a328c4248c9d108e19cc1f383e507b6025c04c829f17ae1be46948cff00220754574808d142e016c02e86e28133025c05986b911da211c4218ca1108a328c4248c9d107219e41f383e1010e003c00b8cff19aa068437c8a7517ae170c1a480990f8e285c4b682d30a4203f443ec85b10f9025e05986b9108e210c65088451946212464e88390cf20f9c1f0803b187e005c0d08a750b860d246208a170132025c5eb8ae90df247a2620c847108632841f383e1007619e461f8017034229d41a485c301661ae44228ca310923274169852118822f5c1ed88ed07ca473414b4c4190721be43b7918f12a930fe1f291cd108623b44228ca3109232741ed829f17ae1be46f640b3a39a23b40598c3d87b60f9414b4c3b807a33f25e3cbc710ed02ce8e688ed1086211c65088451946212464e83e507c22f5c37c8e1f0d761af46388b9f04f201a40318a1701662ba405691ce986f1a9c36e4c358d420892619c02d0219308e1e488e3178f21544b287c2972319f433c83e507c201648bd4b898cfa0f9c1f28069021d2cde34b8849108e1aac12c86dc959f16d43e348ed909221141f283db0e5223b48e68294940f0fec4d6c8f5042923b64768957908e211434c879491db021c42288490dea210c423867307ce0f6c34c87230dd21bac3c988ed15d205140e84905914225dc44b48ed9086211465188390ce619ac1ed83d303fe184c1bc881512fa216445381c906ca180462881ad192d232e42b89568e5b00bc08647298e5a1a1439448c987ca0f6c006821f0dcb003c14f40b3836e09ec37c808d016634a2371c6e50d061b8a426ccf919ee110467e47698f8e113c4b484d792b224121e1c01900190846028800c83cf0f941f0827104ee004c87a40d183ce210c4248c3d108e30fc0688c330d7616fc28e83c3108a31044d688390cf219cc1f383e104221a4c3ca84d7178e0b3437c83770ede254c4aa885310aa25d44b288150f8e184c3078349159e30d45348145026a47f40d044d784221a4c42388451092034436d87950d561b940f383c3108626b41f283e107b646f410d803b053e003c26b8a6902860fda26bc0871086212461e8847187e034461986bb0b7e147441c83490f8e259442a84d7040221dc567809d140e0b4c07e44d7810e210c4248c3d108e30fc0688c330d7616fc4228c41107247a426b86f7140e028461a43f78cf20f9c1f0819d23a20fd608b800c8423079c2a78843109230f44238c3f01a230cc35d85bf07862114620867d0ce6387c37c86f7178e30d41fa84cf010e02840538a07159e135c1a383431712308c10d821087eb210c4248c3d108a31041e18847187e034461986bb1c3e1bdc61a86f9178e079c2df89ad0cf20f9c1f0858107ea021c05080a7140e2b3c26b834914d206840ce811722610fd64218849187a211c61f80d118661aec6b0867307ce0f6c69381d5159e06e46cd41e79086212461e8847187e034461986bb0786211462089ad03ce09445c88bc7045a1be470f42518d3e10420f3c843187208b4339867d0786210c4228c41109230f40688c3303ce30d42678087108e30fc35d89ad0cf20f9c1f283e11c3e1be45e380a1014a029c5038acf21b60d1c1a48343171229a4611821b04f201540068131022e06720f3c6f707ea3802068c847108a19f433c81e70076034409f88cb08f104fe42388450d3e1e4a068c67d03ce00ec33c80d108ee1ae412883f31086212461e813f186a14644228c410dee183c41c8769010e1294485890d10a6215c4a9897b0ede0f0440a40d184a210141f983c31086212461e8845188204fc61a86f719ba146430781e70076211c61f883907ca0f841e9845507ee387c35e8b8904ee1adc1218769010e12948f3890b10a621d449789530cc6034450382d323ca03e2068c8430cfa0f9c1f2810d01aa03448e94769908604fc61a81e7007619f41f383e50ed10946421813f186a079c01d867d07ce0f941288769821e1da4503425184a2079c01d86790cfa11c41fb8843109230f44228c41027e30d437b83c30ce60f9c1f08d630342160c534818d1afe04642d2818484a3079c01d86790cfa11c41fb84790d72210c4248c3d108a310409f8c350dee09421fbc843109230f44228c41027e30d437b81e700760f0c33583e707ca0f841ed83d3006200d421581f922da35fc61d8b3702ae29a209fc1e700762124423867d0cf204fc1fb840108f2444c3cec6930db90fde4218849187a211c61f813f17121af41a381e700760f0c4228c41135a20e433e86790ce60f9c1f08c390b76182c3e3896310a624741fb86f9178e2324503803d14d2) (ReplayFast.packedGroup 6 0x5ac53f83490b8608044228cd1107219cc3358d77031e225c429897510221f5c3008d670bd6332204cc843109219ac0be83d307ce07e45b4811d108e333c0b58a7f0692170c100884519a220e404c84b10ea633040ab8d31031e225c44c885310aa47fc4718b03014e027c6b38be71442077416583c88ea7210c424866b07a60f9c0fc8b69023a211c667816b14fe0d242e188390cf210ac2d785370ae61f0c8f68cba88632164490442b9092210c33e83e707ca10c4015842b195a04346428a21007e02f4673417d823a210c4238849199e05ac53f83490b86080404388390cfa19e433583e707ca0f840a98033004e00b401a818f021a225c44c8a2110a6215448588e3126246ec5b4920f0cc618c431d8637199232b466085030a12120c0be847b012e0344250839907e60f2423882c7190a327460e884d04de1d4c34b86daa41f210c424867d07ca0f9c0868a210cf219ac28a851f0a3632b464280970a0612c4238416b9086211c0b5920f02e205cc3db520f82d6483c421884702d2059c3db520fa416212442189c90019236e4c188daa41719e41f383e1002e003c0d0416b87ca0f841ed83d322da003c42488431392211c667920b001a015402b816b004a1b8c3968b69241b35ec6a381d71b35482e1f383e10cf206744228847026604c43cb52098bfe1f5c40852078dea205243ac27910ea00ec07e51ff907219f433988a112ea37ec40a80870dea133a8fec3490f86064c8fdc96b23ef24dc44d51f39b9637442208de6a3831afc8e051f19092210c35882b50eb1479e5fe8c0f082e305a8ebc17522b537ee1bc81ca994304542a4484d994221346fd84471bfd474e42391d68e5b212442191d30d761cb28e9c8491086474c642519987ca0f848cc4c3b8d7a30ea8f2c849108a478e34c8724a3b3215c43c416b8cf219ac1f383e107a605ac8ad802503f1475e42286990f2546264c188aaa2f719e43358115022216ba86dc01f0825387e00f918891630c4c3cb484b909622c410a495792ae36be1898b8382262dc619a82f292af047404b8847108a210c41c83e507c247341898c9712ae30f43498a2504e2387c6e18daf04922f045e18b8316e2183c1b78343102a478c17f4d15908e211468a4e0187b60a5a67fc693192d33560ca81110309328642684491941314633c867d08e2212442388450d261b8c8eb8a16944b21244228843144a314466841478f2a1e4c09cc1470271325e423884506261e5263fcd5d042d23d647a83fc9503043c510472d8d822ef209ecbc30d76325a09cc1390019026604b88430cfa19e41f283e111da026463f90db22f611e409e872d150200dc13b8c9d0dee387c7008cff1b86092c2248b9895030264396813d22f623b463f90db012e0f941f08cd515020c6c13c472d8d321cb266ac00911da31fc8bd8099027a436c04b83e507c2255c540827904ee08ec8ec9142950319f433c84791086327454086f719aa387c8e9c6bd173104f64238845027a04ec3cb51c1808233f28bdcbd70131436e42288430cfa19e41f383e507c2436c0188035021a456c5138a8317ae444e4228843108e334c4248cd10cfa19e423c8c8b0d7600fc67e50db908a210c4238cd31092334433e867908e22f5c66a8c8a98ff00ac0138c7f1a571a0c4238845108619e433583130f2e15cc2d787b298ff0264396c847108a1e540a28792813323b404b8849108e2114421809919a2334c583851903fe184463f802b004e00943968bc3068e1af4695843f908a210c33583d307ce07e45b5884719a620e433e867908de351c6ff8e0b1af6322c0f2843f1a93198c3e3918d126134ae3968c7f1092001c00088470dc6015c189814898a31bec5f4472d98fe3524012802b005221144218099160e21246688001012e211c33e866b07ca0f841e982710e5a016434986db18a2289c352808f058214246958d7f98421cd46594d49800e000418d86a1029201541124c7f813223b4423884518fe345618d8cf78d421e5263fc001012e33740558c7118fd33764228843108e334c4248cd10cfa19e41f383e50e5a04345e18031019a033c35e847118421d7465986e30e6a388263fc84510862124668867d07ce0f941ed810f053e289c5f480910df634a204cc00700020264189814e98e3212442283e507b60a54394409991da001c0008097108e210c33c866b0ae60c4c0a480990056009c2d790f10d061eca512c849108631c204cccdd0002211c422867d07ce0f941f083db07a645b401a802d02e605c408680d1013219e433e8471108e210c1f08d1518fe32245e08a250082213263fc6790cfa11c44248843067e31fc4268cd5177a01045104c7f9092210c41c8c8517322b9463f86f70d7a16d48f44cdd87ca0f841ed83d3005200cc8b64cd58d7621346ff8ca18886382a540c849108e19e433e84710dc6210c6448a811782010c4264c9d9092211c3718843199e29fc5de8c850d82325e0218cfc98e31bdc37e8be698a31cb40558bd78d26211c422822d028a1e5250bc849108e19f433c83e507c209bc23886ab0db523b62c0813e812f47344768843109232744228ca3012e1be461e8bd68e5b19f41f383e507c20144396826e937b0dcc17f88d78f8e235c4bb896281672e7c1fd40998d261e5204bc8ed239a36bc04b80b3108626f44238845142e))) (q (q (ReplayFast.packedGroup 6 0xeec16780eb177a07b40358b6902de456a077c8431092211c667842b0b7e32142da8cc10caa225c0be8a7f06862384456884519a20de40ff8099107234340b7817516d203441cc83c903da0b3c0778bbd00d6338a215c8431092211c667834312c608ee41c87c2846f0194033872c82fb0d0c0ff85c3023e063a04cc09902d7211c42190de81b3211c422911081af259c44c40cb8cd60f9c1e9811703e9027647183c88133026442488431392211c04e80cb001a035c5b4817702f21eda06bc843109205ac53f8847199e0d242e1883922f22114421884919a20f6c065809d01322724006867307ce04440e88b0306f2184c0b58a7f0232080404388390cd622844ba81c91022069c3eb85ff1991032e0b58d731086212453f80991392027400681130196211c42286790ce61e5c3ca869f0236160a065c849108619ac1f383d305da03440fa815516d10276424816b108e19f433c83e507c20064007801b04de32748e384710d521e7204cc09d01ae00b46b98843109202740b58a7f01ae032c5b480cf195a18ec0668c1d073a00c4012802f0ea61ae405a8099108e333c1a485c30402021c4228cd1107219cc1f383db02aa03443e2896112c6217442988ab114207ac0e88b030c2606946fd8c69023e0bac61540d79086211c4248ccf0cfa0f9c1f2810d00a6014439686e31bcd02764218849108e0f941e98a2102fa027401d802500520164642851f01ae1ae406c8c1d05821a9434986da81b3210c4248847199e05ac53f83490b8608040438839058e215c07e40d790862124510809d0cd600941e983e7004e07e45b4802907ca0ae460e80bb01ae34dc89b86ad1a95035e4248843013a00a41f283d3004a28840be8059190a147c15c802b0cfa464c26e91f2813b05f44218849144205ac53f867d07ca0f84215809d190a00fc28f80d701b21b3413b884d046e08ec8c984dc8d9b2124423884307ca0f8435286db0d0a1a5c692875881b3339c67c8849108619f433585091a02137c65640d7800e212442189c9108e0f941f0802f03ce09bc34b809f8d4e1b6a04ec17d013e210c4248a21013205ac53f867307ce0f841ed8b910d721b3405a802f01ae32b428a80d905962f9c8de8c2b023e027206cc843109205ac53f8201010e21e407c40d78d9a02d40be8b910d72210c424816b14fe288404f8847199e0d242e18201010e20e406b80d916d230741ce82c710f203e407b8657031a07b4455885d12c21f1a43cc843108e212466783490b8620e442bd18f10ed1b36421884902d629fc510817d085619e433e847117221b341f283d3241e13748c5919289bb05f442188491442211c667816b14fe170c1008087108a334441c8cad0da230743ae80bf058e352c6a180f909ba134c43c8d4510ae12c449980970c1e198a368c3e507a6462a215c0070002212442188470cd60f9c1f283e107a600d4018803703f209dc1378b690d521a5c21586db198246540ab8cad017a34c20bec84310922884003800102d629fc1008087177a00f4167817d193a1b4442a887701fa03dc28a80b5195a465490746d1807a210c4238849199e0d242e18201107219f433c889912ca06440a986d103c611da368c00700022124421866b07ce0f4c8ca8031195a339c0fc80bd16d105f6421884914422ef4167816b14fe00f40008847199e0d242e18201010e20e4012802b00ee05f41b9cbc701f905f64218849108e19f433c866b0a36145404b8cad0a061424258846f0d4a1e7204fc8431092288404c80070002211c667816b14fe0d242e18201107219f433c866b013e05f428d85150a3e025c6568c85232a0dcc5de803d032633a444d802510b2140c4b584b103c611ba1b9c001000e465442288470cf201645c891af0da21e4a04fc099108621240b58a7f07ca0f4c16382cf059630745de8be7046e027c67480250571078e35c87c482fb210c4248a210132211c667816b14fe0d242e1808707ca0f845eb803b007a2ef40be91cd04dd027e01d83e107ca210c424803d177a05f4137820d007e32145c886b9108e333c1a485c31072027c8de8c2b11ae0c020bec849108619ac1f383d3005e00cc11b8d2d03f2307405d8b68813f2114421884919a219cc1f383db06f202760e88b028133210c4238849199e05ac53f83490b86021c4228cd113920f841ed811d01320f041bc837306ee2c0c6158be7028a461404e80971442146c5eb803b007e00f46428bbd172246f410d8e1f0da200dc50b4099823a210c4238849199e05ac53f83490b86021c4228cd110720f9c04c865d0c26183c5818097014e027c5f38a21059605f48dd8b6903c61f1c35c8bd7007e00f46428b9117792f5e100819301fa26f644c896710ed078e100896512d6215442c887711c6226c07c83c903c6063a0bec031004a00bc5eb87528133210c4238849199e05ac53f83490b8620e40be80990062009401787530d721f1c08e8843108e2124667816b14fe0d242e18201010e211466888390cf219ac1f383d312c625ac42988591142226c6fd818f160607d45b48157198216bc29b91ef137a32ec0a28c2a8ea719f433c83e507c209dc23b8c9c813305f4421884902d629fc33c866b07ce0f4c0fc8b6901321d4c0ab8cc1085616bc6b3c67d0ce6255c886869912431a7c2624753823a210c4238849199e) (ReplayFast.packedGroup 6 0x26211dcd9d1a5206e46b141e9a28e1dba0e3cb050d7a2ab20b6c1ad034a2d9a068c3e507b631c414f409990860f941ed8d290536015c4f5809313f5015e047809115650156421884900aa2c0c04c91ce80ab026442188490cfa0f9c1f283e107b60f4c02a815301a2043c8b68a2114fe015c04b808f19c606344ab8d0881db1ca45128d2880af19f404c80570ce6132c37a8843108e212466783e507a60f6c1f0805502a603448b68a7f0692170c4228cd106f2184c41c81c681a3015c4228843109233441bc86130132211c66788390cfa19cc01d80d1197603b453f85c3069205b461f81e9099505b60ff884510862124668861306f200ec0688cbb05fe05b40e4809907ca0f6c0498be70536210c424884519a2184c1bc803b01a232ec0768a7f108e333c2e18349107207a637a81c783d220520b6c8a110a6258c42188490076034465d80ed14fe211c66785c3069208ea076c2ff00ae01540a988451086212466883790c2607fc04c8847199e20e433e86790ce60f9c1f283e107b606740a1811d1856071c45188a710aa216446c897d01da205410686f5053e05b217fc05700aa054c42488430cf219cc33583e707c20f4c0fa8b69034e33242fe834314fe359c0ce40d180ae01540a988451086212466883790c26211c66788390cf219cc33583e707c20f4c2dd82ff03ea2da40d38cc90c0217f43eb8537102225e442a891f0abe047409080d085ff210c4238849199e16ec4228cd100ae01540a983790c2607fc04c867d0cf219cc1f383e105fe29fc0ce811d038e228c42a891f0ac20fcc263895685ff16ec0ff83490242064c48281c681d7047c17f40d1833a29fa02bc05502a602644248845108619ac1f383d303ea2da402b8cc9034e18c468880eb14fe05540688411023e30ac2158d9f0de21ff2215c8451086212466887e305d631a2208c843108e212466783490b86211466883790c2607fc04c88390cfa0f9c1f281c71142214c44b892f0326198c01d80f3150103ae421884907a619ac02a815307ce07d45b481a7108a33441bc861303fe026441c867d0cf219cc1f0819d023a071c453895710b225f440a86f511da133a02bc05502a62114421884919a20de430981ff013220e433e86790ce60f9c1f080eb082229fc0ce811d038e229c4ab885912fa015c40a44119086212442380eb108a0d0c65d8121116235421a1c84310920f4c335805502a60f9c0fa8b69108a33444238ccf107219cc2e1834902ae330429f85ff0fae08de1bc8613102207a68bc897483c714fc2c1419587b60f9414a8849108a025c3948a251bd905d6353868e81d7210c42483d30cd601540a983e703ea068c5b440578dea133c1bc8613107219cc335869f01b2482202ac8451086212466883790c2620e402a885312ea481c0ba805510a6228404c88491086272433e8673099e065468681e32262015c0758cbb080232120f1c099022e34320cac1951086212404c83db07ca473414f8be7050236920cac843109201544298975108a33441bc8613107220520bad1cd0132212442183e507b6025c0ba829f17ce28940498d2882eb473404c8c7082e7160c08c800c82df1a8c208416d8996050651280968263169c19b87b681db0d0c18040579086212433e83e507ce02640878a2112ea2474450884519a20de430981ff108e333c41c86730b76205437a80571bf6158404783f3099e30fa02bc849108619e41f383e1023a048402b40eb9086212433e83e507ce02640878a21108a33441bc861303fe19e41f081cb19c6047401f8057834229fa02ac84510862124668837903fe02644238ccf107219f433c83e707ca225c4b180571856015453f85c3069206440c7803b0242043c65d8a21007a00fc5de8c8501d6083410d8be7011a03b40f1847881db0b2c1f98401012e146c8c040eb90720f941f081e304f10156421884900ae30ac4b189c9108e333c33c83e707ca0f841ed83d301d606748b681310022050c65d85bb01da0d1c5de8055001903b64218847109208ec66740eb92c6026442188471092333c41c867d07ce0f940758cc10b6a03b4510810f046e01945de83470f8903b642188471092333c0758cc10b6a24bc456884519a2184c0ff8099107205bc1dc8347067e2ef4068814102da06545b486370cc607b407880ed19c505be421884901d633044b18843108e212466785b5047505061f383e10cf206848e88843108e212466785b5125e2114668861303fe272441c806b00be321428f86630c6e2da40b2800c81d7210c42480571856258c470884519a20de40ff8099108e333c41c867d07ce0f940b7816902ea05cc5b480d1067e0e641e480eb032a050c0878cbb144216ec16782cb0f8e2ef45f386b9233103ae4218849115a07fc04c8847199e19f433c83e707ca0f840d080eb02822884032810b046e1b8c05a8d611a4e06e40f441419092210c4e482cf177a03be02f800c81d72124421806700d628841678bbc80af23844568897108a210c4248cd106f207fc04c8847199e20e433e83e707ca0d0c0be8a7f085619542da85bb0b7e330465d8c8509ba015c0b7817516d203441cc83c903da02d40858a2101d603ba02bc8491086272433c83e707ca0f841ed83d3033a45b40a080570019137633c83e707c205a4099819c81d72124421867907c2)) (q (ReplayFast.packedGroup 6 0x25ac3df44dd80aa2114421884719a61aec70d83e70cfa19e4339866b07ca0f840d08cfd1506010c01f8bc3144e09e48cc810f043a02c42588e150bfa366c2f38cca887f03641f98843108a04f46168b0703fe05044238cd300aa20e41f3867d0cf219cc33583e10476068423b8a8300ae0d242e1808700360d0c65180b10a3218448cc8bc30d7a386c3e3896312ca25dc4b3890b126212843318d9b08f6177c2fe8cca8687016442388450ebd08ee4228843108e334c11d834706922f0c0358a82847700ec4228843108e334c02a883904762a0c2e183430d7a2f0c0348a270f86015429082d3108a210c4238cd30b8607fc4b2896b12ce24dc43b889b01fa064c04781211946100465e4343908a210c4238cd304762a0c2e18457007603640ff814100aa20e433c866b1ac2386c3e3812112ca25ac65e8967126e1004498889b1946064428c861102a616242d78cc2847700ec0ff8059108a210c4238cd300aa20e4033806b144e2f0c16985210d7a1f044b2879312ce100443b8ca3011e03f20cfc51d0d7616fc3b4413d80b2211c4228d5c80b3211442186a10d32016461e8be880b3210c42280590f2230b435086930d3e05041f3867307b6067c0e8813c833f2114421884719a619f433c83e507c209e423c8bc30e5a0d0a09ec23b0d421a4c09e827b015221144218b0700b21e446168141108e334c02a843f19161aec6d68d61041e047c5e18065150501663508693047604f44228843197a067c02c443f8d421a4c11d813d00a601621a1c20f1b5908ee34f8141108a210c1f3867307b60d0c11d81d517d2328c0768093160d04f64228843108e334c02a83e507c2471c905800f19162a0c13c813c833f1a4c350869f108a210c21f802b033e3374513443f908a210c4238cd302824744541834904021a4c34f80550cfa19e42378c8b109a147435d8027004a35846ff855d087d016602c88450236210c4e5800c80b31a4c34f8141108a210c4238cd300aa19f433c86730b0632f40a386bb0d7a322c5e1846f08f201ac034803b1506289c02c82d300aa14844228843108e334c1a485bb02820f9c33983db00ae021c5eb81c58242074458341479ac237fc2ac8e1a82832114421884719a6272c02a867d0cf2255c0e285b509ba051c34186850d3e1a4c0a0846f002e322c00686bb022a04448bd8e0b1c3635ec2c78cc2828f211442189cb028e16d60e2884510860f9c33e83e507c200042da860f006e00c4015826f021a289c0cf869301a1183e3078d2b192d183e0e28845108600042da884707ce19f41f2802d004e00d40868a270c1e1a4c8ea8c50838b07141a18c96828f211c0a341c592ae0f941ed81c5096e345414b41f38d2605d20e2c843108a255c0508a27014e2c1c00b808703e633fc0e241f3908e211433e867305220c6c26285810f2d071602a852105a6080c08e88451086211c66989cb07ce19cc33583e507c20f4c0f9800d022a04442fe81f519962dac30481a7038a366c45086bd12ee21d45e141f3908a210c4238cd300aa0f9c33e866b07ca0f841e9819f0c1e00a4013802504e2140c5e18cb30d7a351c0f980bd16d5183e02a8845108619f433c83e507c209e423b8bc32382322a0cfc8451086211c669805507ce19e41f283e1006e00d40158271033e2f0c61d8a828b6b1a8489f44dd87da015c215c017228104e63098dfb02722052076c849108a03b404b441187da005422b840e847719f433984c7099e1bac8f240d98d3e03620e3c2010692170c0c791fb0f8d04e64be8937114d034642488470d521b7204cc45700e5015e1ed83d301320d941f680550cfa19cc4898057027203440a086f10dd2132a0a0c67d0ce64794347869f099d034642488450d061a2435b86a90d5e1c94068413992260fb411d86e902821adc35481391b8105061a1868e82731ae402a891304761ba4423884506861e4c3ca81410ce60f6c1f381d307da210c1f283e107a61adc8ef8d190272354c0dc81c684770f941ed829a81a337146e087651b85015e3eb895700ae4734068405780aa025c28c867307b60f9c0e98849108e211442188390e52289411d8d29160a2c1c55980570c1e203416689eb12ea214c4a9876f0d7a1aec5568b8915c905061f6867d0ce610444898d890d6e10ac347869f0d320d0c2678140885719f433983e507b61bc437484cb053605060a08d9c88230f4c1ed8365013105b60b68b0115be06cc551416d82da2d1c0d38c6286870f941ed86a10d320a7a0cacd271b3606e46b04099868619cc1ed83e703a60fb44238845108619f433583e5239a0a540ca87ff0d0a1a2437886e90f2617f4265853f0a86026421c800d00ba043a0cac3db07ca473414a86730cd618042ff9135001a065433e8673090e4794267840901b10d0e33983db07ce074c1f68055108a210c33c866b07ca0f4c21591cd052a36442088c6b18c62b7c5e681a70df206545a38ded03ea032c34c91d30686003464b84070b0510461ed83e5239a0a5433983e703a60fb402a8845108619f426e8ccb16022f940b686f9032a46ec0658ded082200348e98407098d13764228843035a2c1c3f18df688572114421880088230fb442388450cfa19cc279848b09221a1434486eb086e1e4c20084ce86870fb408c90e885ff216c45740999092211404b8729144a) (q (ReplayFast.packedGroup 6 0x2f0c04f8cb30da2018204fc67d0cd6109c284405f9092211c1f3867d07ca043402980510dc5017602c8087108a210c4238cd30282015c8e88a83069203bc35c88390b861f1c4b2896712aa21dc1008055016a016c51380cd019e308465982c90a261cd43b6405b85a6148407c4059908a210c4238cd30282015c8e88a83069203bc35c88390b861f1c4b2896710ee080402a83e70cf219cc1f083db03aa2c1c02c8a2705a6148402d805d016a00c401780f901f60234047803f007a2fa46518c8b178646f48d7879680bb0154421884500ae016451382d31072211c669814123a22a0c1a480ef0d72170c3e3896512ce2554290876d0e5e19f433583e507a6017402f8035006614241608d7e80c31cd4610405f80be03a4696818d1a61017e684818d1a190176421884500ae0164513805b00aa14841ed81410ce60f9c0ea8b07108e334c8e88a83069203bc35c88390b861f1c4b58937113625944b38931040219ac1e98ce719c633a40c881c302a6198c0fc81e516d5016e02a82d310722114421884719a6050402b91d115060d2407786b90b861f1c4b2896712aa14843b6872f10ee08041f3867d0cd60f941e9803b005600a4013802501f607e428482c116d632cc0638c2080b30f9c33e83e5021e0094085405781de1ae402c8141108a210c4238cd3109220e41f3867307b6015c02d805d00be0754583806115060d242e187c712ca259c43b8955013e2e2461b409f83fe00ec35c8055108a210c41c83e507b6289c03682d30a4247e4135809f01f901864228843028219cc1f380ef00ae0174234805b00b2211c4e5867907c2018202fc0ef00ae0174234805b00b205044228843108e272c1f386790ce60f8402f8a8300c306740b9879280bf021c02b803b01de1ae44228843108e334c02a883904020d242e187c712ca259c43b805f23b6289a02fc84700ae03bc02e8059109201a461b405d8282211402d8843139601741fb8a8280bb05040778057108e211411688431916016c01d8cd31396015441c86790ce60d240cf83f3169d016e02b803b01de1ae402c8141108a210c4238cd313960154424883907ce19cc1ed8003001e43c40ea8b0703fe017464586e30a3a16fc02f805b1506289c1a482d30f8e25944b3887712aa03f48fc808d0dea23245f4405d908a210c1ed81410ce60f9c00781d5160e07fc009803b01de1ae44238cd300aa20e41f2806100ba2a0c51383490b860b4c29087c712ca259c43b895501fa47e404fc08d0dea0a7c5f4405781de1ae402c8141108a210c4238cd310720f9c33e86790ce60f941f081a11506027c09e8153038e03b4238805701a204fc001801904de0ccc3c981850b4a160a09fc843108a2a0c4e583e70cf219cc1ed81d1160e04840b98cbc81db2114421884719a60f9c1f081410cf2068454185c3069203bc35c88390f8e25ac49b889b040204f40a98191013e25944b3893112c625dc485867d0ce60f941ed83f301b204fc2008ca3032a07540878b07144e05f401e808f185a2f0c8b780ec832b015428c8845108620e41f386730cd60f6c04381d1160e184433184a108f617f466585dd0bc2365a09fc845108620e407786b907ce0f840a0867903422a0c4238cd3027a054c0e3867307b6071465e413d813e19f433c813d032a11c4202813e832b04f41f080ef00b20f9402b80d1003205ac137413d813e21144218847028219e40778059139619cc09e8455032a1e4c2c1854100190656077813d0d52051e42188470f6504f604f867901de19f4335847101b216bc42388430d4e1eca04fc84701de0164424809e81df05041f3867307b607440a088451086211c669805507ce19f41f280ef23a22a0c0ca8147027a322c0878b91144e30ec5e14195908a210c4238cd301de2c1c02a83e70cd60f4c0158027004a07e45b5819519161aec90641958cfa19e411d846e827b210c422814101de4744541800107ce19f433c83e5027a051c6458477068600c408680aa828f210c422814123a22a0c09e83f3108e334c1a4805510720f9c33e83e50d76067c6b0803f031a289c6198d7a827b211442183e70cfa19e41f284792226322c513884d00620432077c843108a04f46168141108e334c4e5805507ce19f433c83e507c210fc07781a108f22a0c64586bb1ac2051c67e8043031a2f0c6bd82790232087400640ef887e210c4228b0703fe211c6698055107219f433c803b01de0d242e181950d761af46458bc308de01a402b8a27010e0b4c2908372832b2114421884719a603bc2e18349007610fc58381ff0282272c41c83e70cd60f4c6b081470f8e04844b58cbd126e226c0c88153032a003c006854303ea366c66581a716d506564228843160e05040ca42d1801e0032077c03b087e21144218b0703fe05044238cd300aa20e41f3867d0cf20f84541819d01de11bc033806b00ae289c5e1808705a6148435e834701fa051c43d85a5126e330c4b58ace81df0f9c1f081410cf2210c4228a83033a10fc09e8c2d108e334c4e580551072322c28e86bb0b7e051c08c80ef17860b441a387c712ca259c4aa876f0dea23245129131194503be42188451506272c0774147908a210c33c86730b06051c65e443f9086211409e8c2d0282211c669805510720fcc06c843f1916147435d85bf09ba00ec2278907126e) (ReplayFast.packedGroup 6 0x21b64af886c922b25c449e486192e22182485c96f1275198e49c8662920b24cc33149019262198a473c92f0cc5239649686628793239c1e4486b91ca0f22042c86b010923b642480d910861d5a474c3eb222907ae0fe81ea81f7080c07d41ed83fa07b2116c20b0459017600d805c833f0fc40cf40d1841203420b7c02102dd06561f5819491c70df48d8417d87d605f202dc20300b5238642091f891bf0fac86d48d987d6387a46bc3f1194123261f591a4918f0d448de48b18a5646aa457c3eb22ed22b62139138821f082c087410d841604320e8c20703a1103e1f5840e8217082c08541cf840e073a0e9c20703a512361f7848c83f308140fc41f5840a07d23bfc8490efd1df6424877c8ef721243bd440d87d61032209c3eb082515261f885488a8f0fc42a3440b87d6102a21cc3ed087110d61f68434886f0fb421b454b87e2152a2a6c3f10a9912461f78490834308240d0419b8412066a0cec2090339122e1f7848a891f0fbc24741f7840a07da41bc843106d20864228820826b186c09a48ab87124612453c02719a922861e48663232223a244dc6250989226646f83c890f70f2447588e890f31abc27f8877806210ea43ac0ff0159142e07f80de8a0b0a9c83c42c38a1619a428242bd857a0f3c161485d892a0fea42dc54f07f9216659b80d91092211c36e8a75142d215e87688b290ab0fbc0f9414781b2051a429c01508ed1f86423884300aa32c435d8c768da31b442698d448427092410947c7908e210c06c87b30f6a19e433590ea8edb110435fd203083917863c18e128bbf036434745dd8d261a3a2a0c0d9108e210c3da87b307ef0c742c285408263004406640d98d6a0f9406c868307c21a9c09841e796ae02ec50d4131a21209c206cc6b50d66079c06c87e7016a0f941e982b90261036606c86a51bcd036635983e507a6079c05a82b90d5a1f9c2da86b901b10f9e42485dd07ce1b0435e8c7287cf21244238ca90d7e31d2098c6a70cd619f40f380b50a120f9c8dd85df108e210c06c85b51c4217846cd83f703ae04c46bd4769849608c206cc5df0cfa19e406c846e8ebf211442185f90ff9177e35985de8c1f015465886bd1751177e35a85de8bc3382c26f8e208b6b211c2da45dd9092211c2ee45df83ce19e433586ad0d4e183c3d885af0bc2177c3af87c71b76137c6e2475f83ce1f9c05a83d307ca0b04335867d0a1221244238c0918162ddc35e8de68c1f079c35687e7016a0f4c1f282c10cd619f428486a70d12211c422884307ce1edc18e833703f2183c3af90e10ffe1f843b4876c8fc321244238845108630246078c0b181a2fb43ee8e111c4a1aec3c6476989be1da23e3c3db07a6244c1b2475f8ebe36ea307c0b51092211c42183e70cfa0f946028c13182e30545908731017a38844ff860f0d7604340348bf68da31f843e38e0e8b6b16d43688b7f0d762dca3f3cdb7054e37ca2efc68b07ca0f8413885df04ed1f8626d84df1c0d1f1e26a8e168f8319cc33586008f7f108439e879d8ea623f23b6c76d1c2101de424884300ed1e3688282328ed338742c78d808ea7257c4a6473f917e23ba396c6f7012d19564248847190233143608bb68b6b212442386548a27257c4a6873e83cf079c35a83e507a60f841ed89131121079e3568d3d0d6637dc6f98683108e211442183e507c20f6c1e98dd10d4e1ad46f382bb11221e343db831d066e35cc3a98de10b1e079c176879483cf1a2c424851303ce1da42da87330e591d4e34583db07a6046c28981e706ca16d43ce87310e661d4a3cec5b51092211c28c87dd171e31943608c468a33212442388450a311e361ed83d30f620d942f0472d9762245463d45b5908e210c02a872d0b6a1afc644476d8f0638223b4c60f1092210c3af875309a2105c8f3873117f11d7e6b6858f1b7d1d4e11988c5118e24ac46e890112a2107439e86bb0d7e2ee2307c849108e183a368c6bd0d7e2fea366c18d1499195660c8b7d0d822fe2307cc1516f61af460945e7884e21244218c550e66315a2f0c6b3108e210c33c866b0f6e0bdc08b811b0b5d177e00980cc8bbb2e945d386bb172516d642388430e5a2f022c4c849108e302c60486bb17e9150e4b8894a8a83448c119451d8026003228ccccd17761b0464145138d1619f433c846f08ee137601290e489431f9c3f0805688eb1a2c341801b081d11ce3ec8c60889f211404b8c4f0fb6312a21fc44107f5109e39b873500a9101605e80bf16450fde424884316ae2d543998b1c87eb1e0c6f04373992a324c37c8bd28687025c4248845191a1cc45e886f9191d01de5fa8c770e6631ca03ac077000201d2164c1ff02420d140c9423b8f1a1a3a116c2df0215079619782f7074e05fa0eac4730cee11d20e5c52b0c2e1a020e3c8410ed9071610381d4838706240c1802706a606820cfc11b0a9905461bc881282970544001814a832b1a6c207417d8d36104a0b9c5c70c8e149434041418dce1d8209fc6d30daa01c209ec02d01b903be0ff8375011a072a076c3f1022a453a068c5cb0339033601383f4813f44841184061935a0ff202fc6b321fd017625880aa80b324dc43d4057908a210c4238cd300aa20e40a080ef0d72015c8e88a8304020d242e187c712ca259c43b895500b2021c02e805f144e0b4c290876d01fa1cbc01f803d1916))))) (q (q (q (ReplayFast.packedGroup 6 0xf942f3823905760afc01780df0922123426780ff013600342a2843b08e221346218c468bcf1a144768df28473179c11c4c4398861cc4624484d8d262132659c4b10919051e2d3814699630a5c0544cad80be3872636c849108a31b437c8c6e9953161420f4c73908a210c339866b18e5328e01b8438994300d42d68438993b0e8441349fb93f6239a64bc39b104d32366f68da505023482645c01f081d32263e1839f12c232164c0882698e3004c6384c819c3212547024c7f84360a5a63dc249045d31c612b822297230fc4628407780ee0f941e98b910dce05ac15d4b91972205ac63887c698ef44944a04b9187e22e4263ac31d05f20bca639c5fd0ff92f061228bc098e301dc06c884910860f941e982bb05721b9c27f875698d700ac1684c698926102a631ce210882383a627c0d91092210c1f283d305760ae427c8756981f367c03f8d4e980f13cc5fe42c187ca0f4c018803705812fe6124823097e70a9c1174bf1805610e25f6c02b176f004400643f58dd229d203bc3f50dd201dc1f68b9181b229d634c868e920f108c3d943f587ea37da0bbc17703e922b6015800c90b310a447343f580ee017c1fa45e18bc23862368c731183508e65f6884910862fcc3988bf081970bcc45f8bb680ef313c6f98077115a01f46904077908e212406c80770d221b7412286db18c619f4627866b0a02032c11c826b2216216489b822f0da222f46d4910f18d1216606583e507c20f6c1e9889084732124422867d0cf20f941f0847104de130c14887288197211c42480d900ee1a4436e867d189e19ac631850107ca29d442c84c30036104c065810d01b2211c421890704721ed2483c01b07d6445433983db015604dc0e848ad98c637623f3c41d0f8321a448140cb805e23a406580e48da3211c42480d90dba0f941f08229120e09bc88586d080ef318c03b8dd88c1f0cec1214077989e37cc03b858989a6374203bcc6b0d360fac06c8d5500ed079e12b8bf880ef301c33e8679189e19ac63185010b1201dc23b88471086379c6fb81e70f82183a0f3cdf700ee0364421866b07a62e4403487c1115a02d43f381e704860cec0fc48ad81c234f23e0c8ad10921ccc3ed87c1194d301e635867d189e19ac631850118e237dc4228c0d1086303c3ed87c1180d1f8637489588b13318c33e8c4f0cd6140421e8dd109a61f842c48de68fc3379c33e8c4f0cd6318c28088ad1ba2134c21e8c6b0fc231c43ec8df698e31a6c1f580d91aa931ae33c867d08de313c3358c630a0231ac8f9807698d7313c6f947e58fbe1f9402b4c69908e211463f4c658882281a5fec6eb096e12325fcc029047d16d62da842707cd01de424884300ee109c5fc873117f9318e34c83ef0dd6177a62bc44118ab0fec900841c98a31a743474c4f81b2212442186e70eb130fe375848c987b25f440a4c3b86fe074a61bc6150c0130ce016911a985b044c18782f4985700842074c2185b61df260ec0370485306615e82bf006e0b5c1204c17876207da035c06b06ae068260ac5cd0b8a10ca609c69f0aea114c00d919a981734fc6a0868098130b640874c059af635e41f44bfb8852468a5fbc54f0a912fd6352868e949b09ec5264be983ea03925f3c38305aa0fa25f2c6af086d2f4629691a686130c2450d4bcd8ba206725e3c2e10ef92f0617c822497271aac5c94bbd888e10725dcc7630d8d2ede18e8230974f110c7324ba58a4e10da5c9c259047d2176224885c971f0c5461a4b898fe21e6a5bfc58508712a8e2348aa296fb0c741794b7396e602aa5bdc11b05e92dde05582d516e70e2414b4b6b900e208c3fe4b698d3e43f2590cb210a952d5e2f785f50d012d561ab8270969f1a7c2074b378ade1524590c00308252c76293877c960b1bb44ac4b038eca1b1a580c25b047d2a0e01b8a8295cb037c16c82ba95bf005422b919a959f114421b4ab38d52115421b4aad848e0852551c015115d2a0e354845508712a061f586950d1d29fe40386fe94b3111c20f4a4d848a088a512c4491cbd2886403870494370d8417a4a17862a095461a49ff8d4624f24b1c96313f710a440849cb8982104a4e4c2f90f3126b6221841e9307149c17291a692ef12542ac83fe92eb093c10a49718b0a134421d496f856a08fa4b3c8191005259615087630eb5257e478891d0e0925661f5915e92af1bb41f686af228525561be829a92a30c3c179494f900e1d8c37f494d8d46104a4a5c6a30042104a4a3c069015524f601082269277045c17b493985f2086249bc2f905e924ce26a842092631dac497c8cb120908de41e8236827307fc09c492d907a47a2495c83f23f91b4639786d084a30fac1284927a3662962483c0d9222d0b262de82c883cb045c0f24099802a02620a8c83d02a123ae1a891668f8b20fc3e241c983fe0722413c83b104d20a641d8828904b20ec41240f7840603da3e1c83f0f85203e41e880e81fb080c07e40f9840603e23b7c8410edd064e1008192831f08040c7419184020642408c83d1021205641e8814901b20f44064813907a204a3b5c8410ed5235647588d491a723ac46948a991d622a246ec937120d225646e889491132374444486991ba21a2449c92b1125221e495888690cf24ac433490d92b22432467c959119d247e4b38926810b260c0424885929e221248ec95f128d) (ReplayFast.packedGroup 6 0x1ba48b4425f84be0cac120405580aa2f9a250c05516ad072e02a81ca82e701540b9448580aa465a1f4c05511d50f9602a91b487b70154340419780aa0fa20b4c16901a101de007802d032e0dca02ad10300ee1bc41f780550bbd0b062ec84d1092108e624984d1091905ae04b8b6481b3069c56e40779bee211c06c88430f6a12843f2910307de01540b5868f2266303c8e6910300aa0fbc06c868f07b60f9403b8297108e2114160848521de08e2242d1030dde37ca160d103090a1224160454189a2107228ccb9f07f9145e3638a4d0e05135e2798490893b0cec120444f8b5a10ea226c63d074246e2225ca9902aa28d2213ca8d02ae28b21f3cae7169a069462543e1950e2c5c0d68b1487a714fc2fe437381fe01ba1a3d1d911490b06424884505822f4c5f186f717c10b0613d8849108a331c16041478042088a04bcc61034a2bfa02ac147012e1a14424884301b201543ac82a10eae13441a38d4509fe47c470385411b790d1e05a86851092210c06c80550eb20f941e9816b05710d0e0e880ae812f0d1c03b81470cfa19cc33583db07a60d0c6c88df70c020d942f58921108a025c64a87dd089d0d1e03b8ded092a1a7c6e543438d0a01541f283e107b60f4c4898d91112247c403f8d3c85832124422837282f30674037405f866605fa02ac14700aa376202bc00f10e9015634980771bda1a7c02a80571c05015602f876500a9017e34f80571bfd0156350867d028e19cc03b869f098a017c02a84951b95015e6f9869f0d42017c24a867d028e19cc03b84c500ae015202fc3e500ee380202ac05507ca0f8413c814700ee212433e866b07a62f54646800f10ea141c15f8343084e2ffa02bc7651bcd0156607805f00aa1d7c3b285b5092a1a4c34f8dfe80ab01540bc83e701b2211c422884300ae0b044838c8e8583051c03b867d0ce6100c262405780aa015c3af805f0e6605e41f3814700ee212442388450cfa19cc33586e3068e32bc64f8bbf183e321c28384c508120b0406a80712382288a1a3c055028e01dc422867d0ce60d1c4908c6e868f1d7c607805f0eca015402b87330ece05e41f38415028e16fc22588dd12d61a7c0a38077108a19f433984c5173a0d1c3e2444b80ee211433e86730cd6112c22683f3098a323c6008b9d0a0e03540208a1480bf01540bc83e7082a303c0a3807701b221244238845108619f43398ccd19562eec1a387b308461b8c64185190b7e38543e2896909ae017c4908c9a80bf145c24a844a80ab1d7c607854507ce2f3c2da869f02f20f9c60786a100aa1a4c33e81470ce601dc26288490cd6017c2fd849d1bfe389424a87db1925127633981470cd6017c2fd80d91086211c3d980550cfa01dc2628849093a1f6c7028c811b6232645cd85890d820fea24ec849093a329a2dac3e7028e017c5e785e0893b108c32a41798d3e1d7c0a380771092211433e8673098a05e404b86390e62326a0bcc6930cfa19cc3af849d09b613441f38c0f0d0e036433c866b07ca0f841ed83d3092a12646058dff1a4600c42da91c7087611e400680ff01be05e40fa46398ebe303c33e81470ce601dc26286fd0d42109c26883e701b221245cd8bff058210dc21e8da50cfa051c3398077098a21244238c9900aa16241fd8dca8b130d1c478891d0e061f641bb820f184e1e44648860b0b7620448f087c2893b1d7c21384d107ce303c350814701b221244228cdb1b56162402b86d10e6218e41608bbb086e10f43968dfd1092211433e81470ce601dc2628c9b093612744238ccd068e20e42a7879107fa30a4478820f123a1c0241cc845108e21246668839197216ec5ecc93512d61f0a396c1470d2a115c70a824f19f5162634f85888b6b036421b82c10b691626607875f028e01dc33e8673098a162437ec7310e59162602a83e7028e1a1442288430ce619ac3ec8e190ffa017c2fe43e7828e1d7c1f385891bb10f9e35083db07ca01dc14b81470cfa19ac2808c0f0ebe2124422867307ce2f6c65587650df6310c64743e78d420f6c1f28077052e051c33e866b0a02303c3af867317b21bf41a184c508061a541f38de697b31a841ed83e500ee0a5c0a3867d0cd61404607875f109219cc5ec87650dee0d0c621c4c50d2a379a607c0771bd9303601b8240979f1a140a3805f18e51d7e34980771c4e051c70b867d0ce61a7c3508e03098a12543af81470d0a32b402f878318e638aa3afce0300ee389c33e867907ca0f6c2378c63052e31b45e74147828e1d7c6f046d180ae212442286d118192f2e15080e48f8f2474381475f8f06210c42286850ebe1ff40a384910f8e13cc607475f828e19cc33585ff108e036442187b3028e1a1433c866b07a6244c3af85af03ea05ac6278d8900fe34dc279803101c91d7e06c884710860cdc3da414780ee051c6f645e7848e027a0a3cc43028e15163b286931bcd051e0a386850ebe0f6c1e98365188e120c2f386850ebe15122f3c077109221141f283db18ce313437e85e71795311e08d854b0d0a1d7c1e983db06ca1e445bd4c438d0a0364424884318861d646f94c438d0a05ac6274b4780520032476cb3d1656056451e484d8fb62d1a2f3c6a1052d051e342875f07b60f4c1b2869f0d0a1d7c0a38545894237da0a3c1470cd60f4c342868703ea23b403b80d91092210c33e86790ce6)) (q (ReplayFast.packedGroup 6 0x82c10380b7040a0f8c1e880190156120c24380df005e0aec35081c8913f01fc6c647919baa16960408d3a83d737540418d8c83c71f243ca41c98012454209ec3110f35047e6e7844319e502de1058205040e03740718001090602aa02fc20b040a081c1048001000604f468e8019002e003c02f89e313aa27c405b8121023e282c500878b0f1e1e445088a130692170c1bc861303d6078c50781a70392364c6768d85114632b48c6824f0f8907ae105820513e208244ea820713c60f7c1ec83e307a2060450681571ad233ac6ba8cad048a093c1238c0511d635aa0d1c0d7013902de68e80171ab1017e68e801700be0f7c1ec83e307a2356a02fc13d040a081c104805f146228fc0d18d930412081402f8a3f040e28c468e81a300323614104820500be28fc1038a311a3a068c0078ced0412081402f8a3f040e28c468e81a3016e006400283d907c616940f583fd11de23dc4308889009604b4122824f048e083c6cc8d8714aa1a4c355868f0dbe1c2c14b41eb8002082c102820900be28fc1038a31034602dc69980dd01be000c1ec83d10a9e1834092855914ba36542a582eb14be0e640f581c906f229c43f9836483d708241028a3f07a2227c452918923b207ac02d863d14de29cc3a687f9162d16961048205147e081c518800314d60e541b585a50a9e18342ac81c91b2a227c2a4918905ee07ac31e87af14e516961fe88f7111224dc096405f9a3a003c00b8019027a000c000820504122adc67a818d007a35d40c0817f063a017c2c28cf5031a35d433d83df040e19d41f18db904de027c5538df9024216942c18b94958f1a9c65c4ab78002000c68e8019001e2adc01e8cf2956f2c341ef8205040e0f8c1048cad15222a9c1378ab7046a05fc56381551ae12ade10382051522082c06e8ab7017633940c6805f1a5d2c361ef820b040a081c1f1820919de063401e8d6902fe2c345488aa704de08d406e8b8b156d2c36104820519de06346b4817f007a0f7c10583e3023e2c345c08b2704de08d406e8beb171702ec69a4b0d841208140bf83df07c6017c175826f17162c340d28d8499731a4c6554cafa202443c1fe8123042d32b6090811f0a3132ae3e486e083c719ec33a81e2994f0c748ae4c9f8fee20da09ec00300020f7c1058205040e0f8c1048021002a006c00f8d0719c2327c4f18a911462063401e8d0b154e05fc1378235027a32ac55b4c9f802a006c670801f1a0e329c0c68c9e995702ec6824c9f8002000c00d8d0b002a0fcc02f8c9e994f006c1028209194e28fa64fc3df040a081c1ec83e307a2327c010801b1a2609bc6708d17048e2a9c5868ca78346343a64fc3df040a081c1ec83e307a2348c6dc8cf50032369c1378247154e2c340d18d9299370d843ff4c9986a20d2c1204c9580320a4411343d38c2a18fc1e94c9388be00ac21b4c919df2075c7ac429d86f643ea14cc29907ae0a72647c69117e93236039806d0b8e14cc1ed41c785a614840e349bd87da0fbc3a485270a0103ee1a485c3032226f407d4c87869a0b5c11a827699070d243e141f98ca207e2490c0270311168608d892105ee45641d381f70b42320a490c11b075a24840fb8c838c8a153223ac4b108e932063448c738486090417982f7074a0b5c1a8830d032d31be2e685c508710a3e1478289032d0a1e143828d032d31b63758c5098cf22ec49f4c6389e61232627c43b0f5e1d72626cbd5174a1dfa625c781174a469a624c6b7006e210c21d85c708f1212616d884917aa210a4b7c02f0d6225ba623c6ef09f21232621c88911ed30fe32085089853149c3bd4c27803212dc14880ac983f09041d5834b00a930763518224981f11e421c4c0b8c322082380c6b10e0130062e985cf02dd25364a6848c8eaf1d5c5ffc76105b6469a4a6c0210d4625342478c2b0b9a190430a852507b52f9e21b843b142b18fc50a41c58c4a07125f1c01304ce088a5f0c01304ce08925edc44907f5210e01b884297ab14c43bf4bcf870e20e25dfc01304ae2e725ddc02f0d620ad41214b9f8c3a0f6a5cec223070608925cdc5ad03092d5e12c86ab0446000412044cd806e10ea264c4cd0ce2132258bc64d106d2c561bf80a895cf21a447b4add88860fea557c3590d9e09e2543c6b7183929360c6804a946b21143644a2d8db209e2511c6410c8e153250ac5c7039527e6256845307b5260e1a6890692430eb40bd864b03f1244e32786510ec1241e16e837d032d23ae35586e091bb082c10480290026237202fc2050412017a46ec25700d9061e3598186912b124c1ff487591f244041fd48498a4e1d3416d877e908f1104363841d108b44bc49f48438d6e10da41cc6890d061cac392852d0efd1f96298877a8ecf058c210889512051d7e2e287318c8e0f6a396c6ad105a1eca393c117066e1edc3fc82f68e031d643b08983047d1bf6001800121da218445f841f009608c42c2818b063a0612368c0ff001e015c05586c187120742340c6f1091d19f637686a50bb919e608c85a70a9119ce46682828cd712bc61f46558bae0d6c0d040938caa023c04989f88cab2abc04889e28c730c34178444f8bae06720a4c1cd002e05220c3c035089d060e0c18007030d17ee34586870db917862fc848e8bbf186c310854a8b7f185c30e854a8b6b02c405582df021916263b887268a8b) (q (ReplayFast.packedGroup 6 0x2ac456185e3155600f435e87c512d20c448ec829f010e03f22f1c3d907c631fa2edc207041627a416985c3069220fc0fd887b12da320a239c20715fa20fc33a83d91042081454d8395041627a44cd81fb0cfe0f8c35c867d0d261f143be896d15f60b4c43d836906ce2ac45618323100a1a2463f86dc86471fac0f941c7840a081c54d8395148a0db40e38afd0692170c41e8207041627a407a820503f619fc19186b90f8a25844b6898110f60b2c16382d315622af457d8bc70e961cbc412816c864720f4103820b13d207ec33f83e3234e25ac57d41c786da20f44038205040e2a6c1ca820b13d2291407a81fb0cfe0f8c0e3880102da38a419191a71c462bec3b282d3104a26144c5842910f620441a0860b15861e2c579432381ea38a4103820b13d2081454d832315f61bdc37c83e7156211cc681803f007a2b8c36c8aaa88e7082c33f8675041211cc2ed86d908d244b403645db84160f641f1820900ea01bc13586e488e700940138d4d03ae360a191c207041627a41048b450da62aac03a803d1a05071e1b6883d040a081c54d8395041627a452280f503f619fc1f182090f461e84565818302aa0cf46c1882d0efa2bec169889911b60c8a07ac205040e082423981c70f461e840c180f50bb629142f181a515ea2b2c0ad8d708bc70814104818316662d740ac8d708bb70814104867507b21f5c410820b03f6081c33f83e3167e28246308ad714da316c617883d0c260de42db8637067a0e643e491a718ba0b4c29088a081eb1f5c33683d1106e19d41ec8821040a07ec10485db0bd2178c568835d01b220f407a81a710fa23b459e85b70b23240448f859081eb20f410282090306082c0fd8207151e27845628ad502aa0cf41cc85b70b2235f449489251016227444c88e501ea0642568c205040e2b620e3c4730cea0f643eb8821040a081c0e38ad115b306cc0d687e315412b463eb866d07a220dc1058207145e2b6c43e81a713c2148428a8ad90e922b4256dc35d0b860d2433a83d90fae208406c883d0bc6176c0fd8bd8946f082c10289ef05a62d02517c205040e2d0c0d38ada81b3081410380d890fb082c10289ef0a4214545a0874916710d761028207041228bc0d38a3c838f1f5c33a83d91042082c10281fb0cfe0f8c10481c7234e28dc1ae8b3f141231845368c5f18ba20f4404c3790692170c169880910fa227443d81dd03b22bb602d81b9031d0d76105820503f60d741af8a45034a2d8c5b289f515da2d8251bc20b03f6081c1048ad715fe2bf44f48a3715f60d741af8aed907a0d242e1896b85a6308a404c96d0f85071e3eb866d07a211cc41b867507b2208410282070d7225ac1ae835f1012071c55acafd034a2d8a0e3ca45041607ec103883f0692170c3e2896112d225b446d88cb10f6334464d81c7034a18ec31b81db13d22bb457a8323058e1d543d78ab4838f1cbc105820513ea071c1638b610e962c8a668c72f0416081466881a513ea071c28a8b610e922d4a668c72f0416081c4f481c70a2a2bec3a48aec901319d41ec87d7104208141038ccf15fe20246f54ccf834a184c5b24a45840a081c1048a45034a28da64dc83f0692170c6a4496b8e5e082c10281fb040e082459f8a0918c22b5c5368c5f107a184c1a485c30f8a25a44b588cb038e31743a48c530c76145449a4b458cfe0f8c36a91a688e70814103847302d91f6e8ec886a88e719d41ec87d710421b3c15684728d9f081410387e90fba05aa156c205040e1f6c06cc0d9168904ce099819c82d30cd435886ed105a45343da8c9b0b92333c19682f30006001c005811b0226045c12182410d1e0ab41ac86cf032e46b40b4820b0b5e450c34c8aaf189601bc21191ca999f0cd4376882d19361ac43da914d06aa334466787fd06c618fc3c4868f07de00241f885fd048619d4156819699a31ac441683350f0e1ed2667c3350f6a0bc43c387fe99370d8464d838705e13336258801b1966123c6318485081d332e08a8119000e000c13086ab048201cc370834f089d32c61f183d9040e082c65849678c2e259a648cc911ea5332630d86c0981f32e46074cc78c7e16ba662c20103fa07162c7815e83430d4c0a185d1034105ee0bd864b03e9029e05381c499870b7c0874cc18aea15ec1ed4cbd895e123a65dd1c9142a2f9265cc4390a4a10ea61ad20308353016247852309212fc6374881710052fae00a840c8e8b1d14293877e972b115c5f84b8b8ab21afa4e5c01b13952e06258848a93070e8c113898318691d7e229919a8b7f148c2df854d0ebe152a593c563115d2c36377849082df0fac0b74ab7910a22da553c00f21e929ce3358641091d29c63538a8094df0ca418382f094d71aa422a86950dbd2976105820707b219fc33a83e3098a02bc52e829691f7108447d853c94bb082c10380190155295641691ca94271a648a84a11862230d2507c20b040a0f8c1e880e301be00bc15d4a0d9a3a01e469d4a01887a091437049f18416081489549d58416081449bc03109e6037a475c5a30865229689382149147110c44fc247140d07261058205040e000c00381c9015502de44f8d3b03d619ec105820707b219fc1f18d8d00f6347402e8dc9016e228c14b84b70dd602ac631800f08e2047c02f48a38416081410380a9015e00040e4c48301bd02de6c6807b1a3a) (ReplayFast.packedGroup 6 0x25c37a82070e2e1c541f08b4d011a0a140778cad0949076e32980b5040a363401f81a5133e082c4fa80970dea19b4103867f07a21cbc2708b530a0e142423d86eb084610945ae863502da20dc401871b169a023c25141c183f600fc1b591a3037e21ec4bf886b1196476410582051b1a06944fa80970dea19b410383d1038203e4329808d011e0f841f387210e3205ac40588130a3e1f5c04e872f106d06fe10582051b1a00fc0d289f506d6025c37a82070a3614841f3880b0e320f840468672807f363404b820b040a07ec103867f07c608244d78b3f14da282401f81bf06e21f7441f85c30d322fc41ae816d0742076c62e83750d721dfc37383bf18a61d1434743bf83f636341028b3f041628241048a6d06e21f7441f85c3037e00fc10380970d3226bc5f8835d02da0e840ed8c5d0c7a1bd428a80bd03820b2c5e4871702d6184c49a8c3c838321ac45091d9038203e21bac83f0dea24b43e28c6112da1c5c43d82cb17910dc66c685e3037e00fc1058a09041229b41028b3f135e025c37a81fb040e1a645f8835d02da20ec1b88c5d05a6076c43d865b0b7a25fc62c88150f0a31821b8c0970d3226bc40441bf807e082c504820914da081459f8d8d012e1bd40fd8207078a0cf41a483410e8e1f7461287a302da18f43c3878b02d6316430985bd0242205409c897d011a023c49a8bc907ce148438c8c5c807f363404b83bf07820dd40df837103760de45e48c2518c21c5c62e803f04162824290820914da2f5c2de85c318b21e2c3ee403f9792025c3878c25041628241048a6d135e0f7c1f1803b007a00fc5c68c45043646a413c41e985a614840f4435d8cda0f441cc88368647148449788e081e708141038d8d012e2fc44078123034e2674402816d0c5e20ec10589ef0c120d740fd82090f0a1e1c0a58b3b164a16f4090834101e5048e6c6880f06ba025c5f886f5041608140fd8207041226644f08a8f100a18c40b6883b10221e143c3814b15a62b0430185bd0682048c079cd650bd617a46af855f0dd60c8c49191831a0e227447380f3032520461028207151e0e8431880d9055a181c426880c901f025c5f88d8d0dea081410381ad0366265c402816d0fd218bc1cb881115420db4407884d990a25ca408c2050412081c51487850f0e052c54b8a8b02463592405c205040e2bec0d28b60901319fc1f187c907321dfa402c66d07a220dc3cf87e38dce29d23eecd8d0fba317a0b5cd8d040a081c0b547dd840a081c55a47479b1a08141038c2f1656069c562471b8dd21c6a37cc6a515011bde3738a128dcb168c2a6463b8dce323a2edc4f91619170633f83e307a21d1c3bf86ab0575147e169876a87331b9c8a8439585a6148449843478dd60c8e25b848e859f19fc33a83ef07d613120f0c2070416017433d867f04122754012837300da09ac23741df868e03f202fc47100bd0776135822283b31a848a841b58d261f2436d40fb8d261f2436e40f58492319204ec09d0fc61f745b3409d909a2cfa04bcd8d013a06d404b409d812e0814103809d03562a3a04ec1b1012f0814103809d167e03ec62e809707420e740b6839517dd025e103809d15ae081459f89af0cfe0f8c07d8c5d0efa469c0ec809706f2184c397820914da0b3c62f85c30692147c1058a0901ea07ec0ee816d0c7a20a44c4898b126a21ec28a82c718a61d345f741dd8cfe0f8c3be820b1412081459f81fb072a1d245f78c53058e18ec28a88a083b30f6433a867d104103ee104809d14da0b3c62f85c30692147c1038ad7041628241028b3f03f60f6433a83e305a614844048097104203ec0ed837106ea06ec0df8c2517922f5c01e8c7f171903ee4d7820914da082c5048205167e081c1d081dd03b20e741cc816d01f62fbc6178323007600f46438b8c83b7076c29082d311420f240de81c100b247dc02d81d7031d076e16981e103be076c1e4805923ee2bb2167c51f013a08245368207041628241028b3f01ea176c1678345067a0d045c68c2f184a2d143d18c5d02da148431e820914da081c56b8205167e07ec3c5878718b2025c30685bd13f5147e04e89af040a2cfc07a82070cfe0f8c420883b107a337c62e816d012e1fac3be91a70e861772167c09d0bc6176c167820914da081c56b820b1412081459f80f503f60f248d191f7085217045c6803d0592147c62c45c1813a178c2ed82cf0416282407a8b450b82148462e45e3840a2cfc10383a1073205b43d18c2e8bb7081c04e8ad7040a2cfc1b88379184a1e1c04b45c1841229b41038ad7040a2cfc0fd83c9234647dc214851f18b218342de81211142076c0c7429fa3ee01642e0829e8a3f1e1404b861310210b3e1058a09059e0b4c5c68b4518b911ce10283410f162ca2180c20512fe1e1418041a9840a081c1c8839716661e8c0b641a3868a0b3c01e83c9034601640d443958cfe0f8c3a5877c860320445b2429f807e147c0c981a9837203f204ec1a90139071e378868e813b29141ef820b040a07ec10383e304122a6c4f48395038e2bfc14f87870f0a2b0c0a58af306ce0d0409185bd19b2068c5558b4515f60b4c04e80d722d6064c180803b007e08345168ae2834700f416781a303250a7e1ec8207038e2bfc1028a9b072a082c4f48a450cfe0f8c57e83490b8611cc8d38afb05a614842ed836906ce)))) (q (q (ReplayFast.packedGroup 6 0x64148822281b31a2434184a7081e1494246409d8ff2025e321883681231acc266403f8d6a1ee201ec66d040a081c1e880970dea363401f80d9035a06cc07b816d01e600f432986570c5a2a540488aa106da204c4bd88cb013a20dc3748802813b081c105820513ba1cbc3a4851f1539024610282071b1a03dc0b6803f01b206cc0d6809701e600f43158a990f56082c4ee8997013a1ba438d868f15261c741f080af01223472079c205040e06b40d989970fae027634c835c807b08141038d8d01ee05b401e803f01b206b410481b31452170c10589dd107e025c37a866d03f60f4407c83b707220e4c5468a8903260274550881312fa24d428d852115262a7438481be813b025c01e883f1b1a00fc06c81ad0366081410482071452170c07c83b701ee05b41c88a8d07262a240c9812311a60eec10589dd0dea07ec1f183d101e62414465816b1526068c1f08717153a0e5404e80fc83470244141416b81e61bd410282070e2a05ac54e4193840a081c4cb86070c0a180c5508a93152e1c340c987510475064e33683d1106e1eb438d416b840e082c10289dd07c60f4404e876b01fb2a14397828481f308141038d8d01ee05b401e803f01b206b410481b314520d242e1820b13ba265c41f80970dea19ec33681fb0cfe0f4407c895d01fa0f841b482cb0246197430386050c062a845498a970e2a2a740f4876b0d721aec3978a91106e100438d86b308dd048e4bf86f5040a07ec1038663102603cc55040fd840e082c10289dd03f603f4331851b0a422a4c38c8a9c81fb0814103812281f300f46c6803f01b206b41028209040e06cc51483490416277441f809703f603f41f080f90247181c3028aa10e422a4a07ccd8d040e081401f80d9036607ec01e883f035a082c4ee820914520d2407e83e10b86265c04b86f507be0f8c07c8aa101e62414465870f0e2e1c7454e82d30646027445086b9150a0d9c545821b0d1e1ad413840fd86d20b2c43d40f9807a363401f80d9035a08141048207036628a41a485c30416277441f80970dea07ec1b6881310f625f416982cb126a2a741f0851b0e322a4a07bc03d1b1a00fc06c81ad040a082410381b314520d242e1820b13ba20fc04b86f503f61fa4317839701ee2a84303836d102625f44bf893510f6146c29082cb15262a7438c83e081ef03641cb803f0c5e1fa401e8d8d035a08141048207036628a41a4820b13ba20fc04b81fb01ee181454987150e422a741f082d306d245fa07bc0971b1a00fc06c81ad036603cc1cb862f0fd200f41028209040e28a42e1883f03f646e2079c207041608144ee851b0a422a4c38a8a9c81b300fc6c681ab01b103ae09081930ac2460c44b40d99b1a00fc102820703622a3a04ec6bd11c100f601e803f1b1a02740d38205035a2d0c4ce8609012e1bd4103867f07c61a645f8835d01e605b406c862f055a0de440a8973130203ac1dd8a3710521b54397877e81d702746c6803f035a069c1028b4301e603641bc8609012e1bd440a89731302081c34c8bf1133a0d740b682ad0c5e03ac1dc882681d702746c6803f035a069c1028b4301e603641bc8609012e1bd440a897f040e1a645f8899d06ba05b441d803d03f621ec075839b0e8d03ae41d8699040a26740fd83e307a221ec1cf8b1b046a0e6415d403d807e363404e81a7040a06b45a18209147a082c4f78609012e1bd45858345007a03cc06c8379102a25e406b916b05922cec3c580eb1649027601f8d8d024608141038a2f03662a7a01fc207007e2b5c6c68205035e2a6a02cc79f0d1d00fe6c680970dea082c102803f148a06944fa81a3038202741dc835f03521f742e1805902d6333c0a8897912f6035c8ec80f9032606e403f80f681f3363401f81a5040a082c4fa8a450346070404e83b9012e1bd41af8059199e05ac0a8897d053e2d2c4bd88cb07262c8c1c88b33007600f45898c870d721b5c470880a80b3363401f8a45034a068c0e0809d03521f742e18205040e0e5c0b6839316460e44599820b13ea0dac04b86f50cda07ec33f81db1016148407e83e10e422d340478611058e256c02c890f126a03e425184d9016a11ec5a987550a0d0b1e105820513ea14841f183d10ede147c35e872f16260a1611a82ba81fb1484046828311a2233402c895301fa1dbc01d803d0d72321c58941db840a082c4fa82070e2a1c5c5a680af011e34720e0c20b040a363401f81a513ea025c1038841107a202c5b287150e2e2d34057808f19ad06fe3a58803106d068e10582051b1a00fc0d289f505a6202c04b820705960f84389870b058e2c8c4cf85c10d1d02761028d8d007e06941b58a4503f6081c04e865b0b6e16f42e18b5d16b21f743d0847302da21ec18087850d9d02761028d8d007e069452280970dea081c04e833d06920d0459987dd16521e8c0b6878702d6333c367815112e6260441386350f522d7204ec20b040a363401f81a513ea0dac52280970dea19ec0fd82070cfe21ac43d91a30792233c48688cb12fe45248fb829f169606fc0d181c1013a22846678611037a18341f3819316b21c5401d8401101611e435c81e8813b363401f81a5040a2c4c5a5820b13ea0dac04b86f50cfe0f8c32981db0ed6202c36b877f050a05ac409809d0e921d2c2028b52850b082c1028d8d007e06944fa836b148a) (ReplayFast.packedGroup 6 0x8fc85a907d1d1242cc12386dc9023110c35f41238e7a048c63d47c5831a29423a8c11b0006120c2ff82378c3602aa0e4c69f046e0724847474b81fe093432280de839308dc3a4874b0f061a1424684ab096a12440e481170226046c00386830f8a1d442fb837510121f2c40787b5106202740fa863914de039406f82d9032d203e08b8007066a0cc40fa8ae501c91d4600385ff0ea2191428547c58d2642823a8cfe71f2a1b0c74d474b8f0608dc3a48117214e3f3434990a10e961a64851474b89f21344089874b1d0a1dac3a885591f011d4685287650ea11d2e7c086c38ab21366127835f831a11240e08ae7009508de34f8749022e0d7c3e28fcb0f061a1424684ab0f8a203c249849103921a6434f81170226046c84d85f706ea16c43e58809046e425a126c0070e9508de7bf90990eca136438488f910fe242c4a1823716061b0c38186ff0aae09343e1827f12c51366003843d088e3a0c07f834901be13641d681f4901f1a7c34990948f8b1a1424684ab092612442ec87830d32045c3e28441087e23bc8768709101e3f542208493087e23bc876870903921e0c08b8113101617dc1ba85b11eaa110421f88ef21da1c2447b888911e2247448a81170ab208dc7eb480f9012202e08b8fd88f8b1a4c3e286930226163c2a885591f0d202634c8693100b1a14341882d17fe0c0211bc76516061c0c37f86c3049a083c11b812e8aa30ffc88e853c86bf1a6434f869302260d7c7bf8117022642547e584f909a21e0c24d88f911fa217c4a187532132426c3f48e830ed6425c3b28739104615423f4c4470aab093c52645518d0a123c3fe849314fd126e2c7842088331f343da435f822e044c20c85591eaa106429d85550ab2154427c84d10f061a6434981131f0e3e2c7c4842111f2440421f844111fe44ec47e875312161c4c24d824f0eca1b0c39c883f06be0db40af441989f213443c186990d26045c342876f08321db47f747dd8d7a1e161b0863888331a4c3c284190f8b045c7e94785822e3f5a20cc4410eca0ff447790ed122a150c20c8b030d86468439c85870b160934644476f8b1e0e4215bc0df056e07d21c8c42111f623e42ec910107211d2608d904d0e9241223b5c4830be21b423a8c685091e124c1ff88ef11e2150c48e87508e931a7c3c18749208d1d4639c8b6b0dfd1d2634c8693022e044c00386850d061d247de8d691ea63efc7e184410ab20ff447788f30a86245c3a88491091a17642fb83750a7a1f2c2c287b90f661cb419888231f8207d43b28bcb0e751d4622084d10d7d1d2608b86850b1e1d443a485590ea91d2e07f874b22151d560898f6e8ea3163c00387090842110c22084d11ce641cc248910b01fe17dc3a5c74701bd1d2634288f911fe440448b853d0bb20e423a3c3b103e91cc60418f0e87430e843b0471d9e06020c783470b8d3e3cc408d870b1e6d1b763b284410d0a2c0c423893f09a222ec36e848c8e171a4c385471b848a2c0a38bc3fd0e2b480438447138882443c880890b042a10fc387c6fb0d8d1c2e799811702263ce4220870b07fa156477e470b91de43b478287098b1e107a382c5590dc7163c22092048dbb124c21f46cf8b8a160a360c6650cde16ba35ec0a9015a18940e846bb8c8230da339c0831e19198e12482471c6d19761ba83db09ca123232dc2471881195e3438c6a8ca7185c2ff463189de0dd2317c383052d18b604e87b48c57112412785188c23081c10580a88c1f219c45c4609866a08f2303c2190e0a181648e88b489c31a0c2704135826a02c2301c107015917ae1d987b48bd30e8c0cb437589560dd22f1c6c1015917861d183a5150d170e1bf81d08b83124460287308b7f0e9412145b7905a1ff22afc029048114867898f1909a63c4228fc34f0339146e16c810c8a0f0ecc41b429385260a2c0cb44e782362dc2270c82d0f69136634187b90f6a172c32485ae80e7098403944cd89e2124465d848c894b0ccc0b544a3848e012a239c11b05e5113e30a861d091d113618e816a8847110420f4405802e05321f3c86912810f8627383c9895612321e2c8f9083d0f062cb8548877f17e416383bb8b7e12421dcc02b08be10e21dbc73f07f90e861508c7a872f09242208518872b1f3c3714393863a1ee21c8c895091d0de622182470a310dd625a83da86e7285424840eb8b7a03aa1b8c20307290db60fe844c835f18740d741e1802607821b5c6af189d0da6350898286cf11444fc413986f204e21afc2011255069635281a48327148c0c9435d895e29ca1a4c00f06e50d0634f8b36836b1a9c0da40fb8d4e03ea099c5d102650c8e3758cbc827b1a8409e42758d3e007c2c0919a84e709d41ee827286031bb452a42d388ca2c9a12fc6a704bd0b2634b8b56858f1bc42f04099805602620a8c61302a103f601980fc81f3045c07c40f38d3a03ca04ec3a9013905ee1d6817a814f0e2405342ad8c9a26f214fc6a9192509c634e8c9483f30ed40fc42358d6e328a110c3eb180107ee08d854883d30d6c227406b8baa01aa0edc6a31855070622483fc837f0d5c0ce41b3892a315a0d7c5830cee133a0d6c38b0357187c41041a987da45d20d2c7710db9068e35083170441064e2928b4e82db15bc2a48003233505ae08b82f282471d4c46040fd8d6a183a07cc33705e503de16a82b881e7)) (q (ReplayFast.packedGroup 6 0x23bc23f841a9287046c816487390e6021420a807b00fe07243498ef490e7021408d901d205a044c7b1870510e51e0618088050eea1e02498c699204524be130896e8b23107c3198590925b07fc100812692572c5435e492988821c22492c6990d42414248fc69921a5243e34c8f9a921b1a4c34c90d4920b1a4c827490180f63b8247dc07b1da123b603f8f1e91cb01fc7a248db8886128e0c684a2836306c40b148a58d263d9a439c693205d162e03d8ecc8b0f1a8482642c18c9e07d20dec07b2015040e85986952125021608d8085020606be03d9010820702140818ee2810b06bc042807b0d3e402a0d7c69f010a040c76e40b98492229463d4085822614dc04240899d961c1475b40858d26021405c81bd0ab2040c160844107e61a1435f84d10922123430b81cf0d3206bc267852b0a5e2b840448a0a8583045c03d8faa837b045c03d8f50817302e42ac8815088201ec3428699206e127c16040b98172110438488f9220210fc03d849f0d323da205cc07b1ecd021608188db11ca23b422086990ab20ff447790ed07e6040c23d86850d7e107c26885870b16124424681af0c2e133c286852b0a5e14b45058c79040602e4420805b10e647640428905037a073c57048ed822e3b02472c1171d69236e34288db11c315643b7c76f04720b0246dc1031d711c0615a87008e971d2c24848d3a0261a4480a439189a21d9a081c391082a1a84081811b1169234612388cd90a2085a303c8070c0d11f6249847c919701fc7fc48b580fe4042450c441120623dc20e8239087d22762b285468e17124c38543918d3e1a8420a81030722226603f900a912f1ef4364480985c620221c8c6a10721225607f80a8883743b424d43918d0a0e4424684d1082a0724349841b112e2e2c22081171129225e20d84150392044c08b807f1ea1106e3428391091a134420a81c90836044c03f8f5c8583163c160439189261a4c0898117082a0e440e4487590ea1c221c8c68507220fec477807f21da1c247d1439188820e4444ac07f1f550e46220858f0582156403f8f6685830e44160855090fb0be410b486b84922c0a422c44318a9204e2208e729023174c3dc4809847e090c1a682788e93107438ac84516051c3e037806d087a091450346058c0a1c0a385c49108fb134462b42af8aee0aba20dc5590edd100e55b812c855f119c5f5423781fe000c24782370da1072608d870b0392040c15786930d3e100c8668083204d100e08b81130806106c23e870f01063d82387c1170106406c7d386c3205111f60418e5e88373e4c74c8fe121861b0c8674403a0c2020c7fb42af8392045c08984030d261a7c34c82ae82071c2c0e481170226046c20d840302061a4c34f869910221c3c38a884d08fa020c7b2447d90d611f443087e901063ea223ec8ef010611f456e901e8e2b020c731470f9f2e3a747f490d1218a434c12784470fd2218443388b311de24fc4ba870f07f5040e08981170e16072420d84030d261a7c34c8749112a040c15bc11701063e8a081c113022e1a4c34f8699112a040c15b871501063d7a38ac44301063d9c38a8f68856f1a7c349883f010621f481041038d3e1a4c4098103010638f2081c4d30b1e1a6434f80070d0a1a0c44b8e950f063a5c41688090ec219a408182b6912f15640418e67092a11fc2a848959f9e225444b8f991f1e3e6c12784470e2623e43844897907e21f486348959c8a3a7c3828e8e8e9322543a480831f3d1d263a48e3f1eea3dc47bb84470e2b1c5442e4749912e20fc3a448978106395a44acf731f7239c441f905890fb111c3f487c10e1120fe22188158ab21c5a201c24d0cca19a433386d10ea2100c237869109891d4607f800700061d4220dc1c9022e044c08d84d108361a4c34f8699055e204441f8815109a111c20e88f910d644047c8885d1f3921ae3f38fdf03663fb2426c083206520567cb88151fd120fe74e8ea51d2206cc75348298886107240ad0d10fcf111c3f387e89023046c3b5d06b01063fe220dc699083613440e4811702261a4c34f82af102a20443b58fa501063f72408c8111052020c7b38f5f03663da2414cf9b1f323e3c127849b0e2623e2408c58f102220a48638083204120a62218559186920564098e5101063922409c8131c7a020c72248138b1e204c0418e5d1cca15642208c3490273a7c7478441171520463f487c109351dae2218b8b0dbb3d5c0418f50883713440e4811702261a4c34f8699055e1b7420d8fb71ea61564408441b8b1e106c82c874981063fd220dc8110886156420d8f771ee623e424a910115b91b767368e731ce206cc73a42af800e000c07f82af01ba193c0fa83cb079e0a5c35e42af81fe001c00187490a46131433786dd08de0ad4157834916aa01c23a8c349037f06fc038474981fe000c5bb80568dbb199433885008393046c0e4909f03921d2408b811302361a1436e8cb309221234249874b0d26424c7c28fd121663a2421f8ae70fd11d2e003874a8dbb07243a4811b0dba1a7c84946dd8d261a643a8811b09f242dc08984d10d0a42d485986dd18ae093c2498e890ed6123a3a8c11b09a21a4c3428751091e124c40947c78f8e23c2409cc5721651d4608d869909f21a4c85b84f7000e000c3428683090617fc3a8844f0c36186407f80d5020202c43178797155e) (q (ReplayFast.packedGroup 6 0x106448341b18ab2001c11888c5112622ec48c83fd087a10e42c281b10a792a3e0e4817b00161e0c0e390008c5b3fcc316800b02f607240e3884d8f064152316c0832095072635981c9023618b4547884d216e26be37789ae909b213485b86f502f6002c34786ed1535213642690d085db001c001825904820bb4112462d8392046c5478a970dea05ec005862d2066071c54dc0030622203e3e48227035b1e640d687948c5b072408d8a8f152e42cc3978a2f00f63b8c03f8f37000e10ec21b85c71bba16a41ba880f22c21f24316848a952f2a448084a938f321e5440c85829523020c8544a8f823641320c3c0070772117c0c34a8d84b22a14111867f178e03ea0f3cbbf03ce095c6388241044a0b541d58c99032d2a2e3e487b292af435c4ab90d8950b2e4c12c8225183e088a53acc9900a929ce31184ce94db020479b436b89fe0ad41b58bba921b0c5c113486b844a088c5ce8241047e326416a829b07562974143418790d60d22035c06b030d18c63788630830f24340c344cd8dde133252ad155202d291637690ae90e7044c7c241c98d66046c439817b00161a3c37790b710e6046c826817b0006002c34786f10622089c80887650dea001c5178437087610f42d481c900f6124c771848b051a17fc6058615027928be279894980fe3cda439c87314591c0e24a817b00060c445088227048a09ec38189451292245445d86c521e61ef42a78798945b046c85441c982f6000c0e44517848a28ba0e4c3fb11de23c448a891d0a2d05ee516817b010a072408b8fa68393021408b8a2d02f61a8403f81c900f63afa51ec11702263d42516c11702f63e8c08b8a2c80d7061c03580db01f928de1fe8a2f98ce2c0a516c17b145a229403f8f04945b020c0bd8fce921b243407e406b867616b40358ca0921b0cec2d68ca109de305c035c24100d6060a2c3c07f1e3505ee08d890d02f6161a486c90d010628b2509c11b202124360bd811b142628bc854811b1219284e0bd811b145e284c1068085039201ec7784a13810a409c5098f14945f01fc516c11b02f64042510c2f905e1284e4528942941719748184a09831a04b2503c449149927ee1ed84a10ad6151a2aac4490aa927be0418f2a935f001c26684f1133f02dc24844fd89fa13b41ed49718b5213f421d490d914a3cda44dc24f160521ae2e587508dff1a6485a45d98c96037a0bdc6990bb205ec32ec0832029176635085d90cba1bfc0bd869921591bfe452817b0d323cea32ec07f0d3205ec80a45d98bb205ec34c81c9010a40ac03d8ef28bb305ec042807f0d3240aa22ec07b1d6105ee350817b08ba24344bb808311ee447c47788bf135e197437a83f3010a000c806896b20063c3434990130d86092463d807d1cb608541508ec704f6442c07f805709da226c054417b88ba1254486897711e2242404188f3122e24744d7865d0ab2047404286850d06000c806896b1e1a12040bd85d90bca405c80c869320261b0c3b28e5b0e061bfc13d8281100e3b1c40180ff06c21af222ec6a10cba412c48685590cba26bc4f786931e6a25c4855811d0d86054c3418007201e3a1c83d845d00f63b844cf8751215e10f41fe8c6710d525c632e904b000e243432e869321561a0c4d78f3513de1e0c36187859baa3a1c858825d866a2a1c12082b1055609743c281968903001c24089710a7927be0429025039201ec77749af8cba020403f900e92d7412c4b1c0831fe5197635089ef0cba1e0c34283f30dea2574452890d0ab21a0c003896b12c634ec79f86931e721b0c3b28e3308ba18c44d78eae8cbb27bc486807900fe3fcc6c68ec70f061a14341800720321a4c80986c30cba396a4f7c9ef039202144fcd00d13eb01ec76f49ef810a27a603f900c93c3231411849bd80f63b3a4d7c49f05021f1c1ff48a58d0a1a0c00388a48fbb03fc3ee499f90f213fc2d4824c921b24344cec0831337044c7ae499982263e0215bc2b70ea1265e21e845d0ea12436089890c930703fc055465d88ba18c631885f70be21972486c9831eba3e0c3428683000e01fc6ac890d1df9262603f8efc930702147c0497f84f62882404c4ff056a25bc4bf880901c125fe27f82b512de03844bdc069086d18c62488631091d11762cc845d08710ae61d582b8914b318c27989d5114905ee0038879056a2eec27f817b01c925ae3428683000e368c4868f1c92631244498848c92c71a1434180071be2243479e49618d2641fa4aec007000613c4266848d0cea19fc65884ce92b71ee41d78b169263120c4218a150121247e22d890f8b3210e2486cc6309e622965f3849090eb318c279884306e6024220dc447031a092c02542b78cde19dc26286d08113092c11740858d421a6415b8089022e02147f580831f590226044841b0d32046c15b80832069022620d82b70112020c34f89308113229435c841b082a1104040808310ea125c08981c90111229620d82b70106234a20dc2b7010a106c08d891e88370adc04281130836243c382869f0d32432220dc085121a0ade34f841b056e22924a9c1171f452296042847f822e3f3a20dc47f0836020c805447f88360214848441b88fe106c439c11b0aa3020c808441b8226106a23fc085023642a4089808510e6110440a8f8282471d94091441b892a163c0418875088222942ac89770aa2) (ReplayFast.packedGroup 6 0xadc7a54957902e1c8a29ec6b302f601ac3c1800b0d1e255c80c90bf0dd614f24abc17b00161a3c03586f10362197485648e5a21e21f243ac3111422089c133828706c60cc48b048518f521e62415c2451955202e1488311044d04d61a384b7052204d41384809862209c23eec817030f1e6c3ca844f030d1e16404877106d5196e40b879a8c5f06340b0462d81062392302c35722b506c60058d5480d71acc03541878b9e160a096c851042901ae08d818702f6002c34786f1025a083437a80070006100c03587831bba28bc21b843b0b8e12042d4807b07b63b8c25a848b0c36186430a80b101561e6c16f862e80d7061c0bd800b0d1e1bc4201806b21722b0c2ac807b1dd618140c3817b00161a3c378880b02a62b0c096800709e625c421b824d087a06c4746406b830e05ec005868f0de21bbc1f9840300d61e0c83e8117066a18b44a4406b830e05ec005868f0de2100c37783f3210a01ac19a862d0c0b01fc79f4403a0220cb63c19018830f046c0c3425d8c0a08520c3c8750d6609743c18083030e42c20d8c24715560ff20c3c17b04ba020c08b81131f061564096832d1f9e01ec1f980071dc201fc79a865b04f606c485587c9123e061c5498e8705f206341238403042d06c62ac812d022e3f3c03d8ee10226000c35c8249036220ac18e87dc8cb704b412e807b02f63b841f980070f0a42ac3e4891f030e2a4c32d8e868f0b001c35c824900c2265c415432d800e0974041817b00161a3c3c1907b066a090412182d7025a11fc0898f8307e642c46ea9155148a0cb485587c904be247c54987b5061a20c40cb432da1620cd4120824305ae156435c86c30eca21243c28f35057e075c1d883b3065a2d6c3c587b490eb42a4041825da0221acc12e900e8cb70be40c68403155909763c1901904ba254c003812d092a266c2ac897712ae23bc48a811d02f601f40a983f315623b1c43a90130f92247c0c38a930cb6396a43ac11d02a604b400382490d862c0c4cb8e5a8cb70be432d425d92a6400c808900f0dea05ec0d489c90e5e1bcc35b812d000e02044cd855912ee23bc43083351b1a3c34120825d048a396c52684d9087a21d480949c98f0605ec55a499d9442085a4c5c649106d2576005914a92b71f2456587950c3e160a4abc0811e1924de08b81131ea9245e21b8373087521d608884368c0f1a243e487b30fd61e521afc95b0f650bfe17c860682231f240da86e105ca2c72035c007022201aa096c6b302590bb60e9814a83931ef44e4412d83920bfc176812d06be05ec0058783038e4112176c12d06be072429b86f502f6002c1f982ed10ea1e0c0e38117066a18b403f8f228c5b2a1c003824109e625c4158843703ea20dc49b87b500d21b643164909822e3ed243ac12d151e0d7a176c6ef12b904b61af82ff03920bb4096817b00161e0c34786f1210921ae31085b48e371bc424845e58f921ed2096c53702f6002c003800307e6079c3c1868f0de21c6c2f28117025a01fc7a7412d90d615643c18875025a01fc71d487580fe3c22435c783022601fc780471b8016001c0018a8517260f441f189d5230e0afa316c007086e312433886690cfe14ac498848b0de217fa2f2c9d50bc90bb60bd800b038e0bb43c1900885db002c0bd81c7000e000c0f382ed0f062af47348ad320721564096c12d18860702096c17b000604b22f2c00709e621d421b8c490de2120633886690a5610662ff848a86bf0bfc0e486f502f6002c003800307e618b41af8419092a255c0f3898b022e0bb451e8fab1c9215644bb844911de23c447989151212245c24085e515a6452c435871b1f5d262e0e482ff0c5a020c20c495783920bfc316841906be045c471c0831f41106623f835f86be26741af891883cf23740f3435f82f6002c2ac841906be12544bb808311e223cc48489170902179480b914b20311c0e0408f2486bf106437a8702825b06341af8bc102591c0e2ac817b0016001c00183f30f061a3c381886b048a096412b895706be3a848a58ea28e074224376908a88331064041872f0dea05ec80188e30e06404a471c00700062a32415d0ab06be3a1a20cc17b00161a3c39786f5000e000c1f986f320f621ac188832d066a0954543831122c2089c4718a5d120d0bfe0e4841915822b420f6c82b03da0bfc4c54ad3822e3ec2568c17b00161a3c3788ac58f06202a560c4190c5a07240bd8ac115892b2e3e4879886e72754279837318c52b1600587830d1e1bc4561c1131f192b060bd8ac10f06002c34786f120312b060bd87830016071c03d800700063bac5088311048a089c0d8828d063a45841b283a7074a01fc79f84f301c9106620c8953083225fe041847e883318b40e4841912fe266a55ec1131ed525fe807897711e2242424a855911e6245c24085e5123a14dc0bd897f156b4064558c00b14a925fe397817b00161a3c37a86f3023a12540bd800700060fcc381831112fe404c63787c915251c0e3b28702955f112412581c115572b9c52644198c5a10640e4497f862204f44bf8226883310643c1853d810642c220cc17b00161a3c29e86ed08322a7e0898f8a8833020c20c453d8a7a2a7604189189537000c508491982263e0a29ec72f0dea05ec00580830d1e1bcc20cc17b00161a3c0018dd514220c44122822703620c748b087f706c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b042a785591b8e005434f919b087a115c3848dcc8bd3044c2f448c388ae09d237dc6b3087117a600885bb1bb617a45a3877107de0fac6e68dd31b8e33142c7913b11fe020487389291a7237bc4978de28bd30c742dd8ddb1b662aac89d88c311fe00442f4877107de00246e68dd30462163c3848245126610f469c807101fe01f468d45e9955644ec46188ff00221dc40068dcd004a08cc69c80c5093516ee08d83f11b1601ec03f8d1b154e34e2166c56b0a9505c60b8800c85070d3c59c408b8492110462b88470bd2107435f88f91206443c4859125042e1b24118836f067e16ec045828312d21f0a141c2cd119e0a0a2f4cc570df6211a1a5c34b0bd12cfe345800b001231ca59ec8170dd22fc43ff86430c2a17f2182c329060a0bca503c7690496470c5034b3b866a320259cc5cb23ad2cde30a864307b52cce084826d08d601d2595c02118392ca62cf854c964f046c2a54ae3889e2b8a592c5270e9a3082591c6170c012c7608d86790b4e0cdc07c89210342060a58dc719178d2c5e19a86b50f75232646485fe962b045c0fa4b13875a0bda160c0dd05820382585c5350efd2bfe00182f283a7189c0e94afd8276074257dc00700020c441798af586d20bd2579c85f048e32bc0254aed800e1524000869f15a52b9e0558529019e16d220cc69108312b962b7854887771a241dd848e95c717142e045b78dda16da570c6150b8a18fc1ed4ad395a6466a56dc24f1cf12b66041900295af14c43914ad5980a46fc2484a15942a12b40b9849095a7104c50a854a95a3061449085d10c9e0f6a55ad19b081e17145cf4ab188b22e9436d4a9f8962103a54ed099054e41da54dc6a90bb9061e34c81868bcf110c2f341118d4e04423aac6930ea91e1635787849083006455a44818a4a1202075c60d01d50dc6420837086db20ec1b641c787de071a0f3c02903cd0efe37883be80e700a40394139907a04e20f1c69303c50ac635a82b093931a4c4e4436b805e0daa4b8c03112e1247e354891e8ce70204339416d8d3e05b20d2c69103490d76375835c869300941a443e18dde0f821dcc6a907712a363598ca094ff003c07f802500e1181e3498606946f01fc79c4a2187da441a43cc02b01fe21e427f80df2216192c3a3499b85ca312a4ccc6e90d3206a21c5c2dd07160a6a4bfc8170ff9254e39f81c0923b01fc799491780fe3c92484c4f12391238634b8a2090ef0fbc355855f8de21772130c6ab04c2157a3b8c3ed17d909ae135801304491d56353829f08be044229ec4f30062245a28bc4f310ed0ade40b917282f305e415b895288331dc436d42b7856e05e44bf42b791c2156415b86f10eaa05e429e817b0016000c20c8909022e45540ba8fd31fae1104508851707f9242629e82b702f21d54470855908321bc40bd800b1212045c8aa917102ea3f5c7e28fd30492110451b407788da01da470c179126d1e768d0879d083904d600181348eab05e43aa897e8fbb020c7e7475582f20adc0bd853707e61d5449b811d022e3f5418881868eab0adc378817902f6002c29b8755126e15648b88937023a1bc40bd800b07e6045c7da8fc51faa05d40c38fd305f20e5a3b7c07b1d751d560bc853d0833045c7e641878de21f720bcc1870eaa266c3828755030e10642c782b70ede1bb44cd8815087a20fc08e86e90d12054c0bd853707e605e415b817b202a2ac44bb920121cd05e68178e61036a1f2454686e1060e05e23b7c755030e1dbc0bd81870016202e0ba901288331d5420c81870edf1c144cd44198eaa0adc378818702f6002c0ba88e108311d560c3853d201910660898f66830f10640c38083056e1ba437686f10d12054c0bd853707e6246448e8113107e20543e48a8d1d0e10f418386e1036a05e613681790ef9106615b81870de214f420c42378f4e1e620c3c1870ede156454e41878ede15640c382b702f6002c001915502ea08dc0898a7f0e1201ec4cc88f912162a7c3aa8a9b1d7209144058b031f1108de005817b22e205d4347876f0ab2061c0898ad10e1201ec47c8f871ef60adc0bd82491d721c4c11b8f8895a3044c005817b02ea1dbc2ac818708823e1a53fc4411333044c7c3476f830e1dbc041817b001605d448ec9190e0a42aa0c3c17b001645c40c3853d20f123c641887fe830f14f40c38559133108de5fe84b7102e1c8c39582e10e89061e15b853d0a6e020c84e83f302f601fc03d8ad30016000c7998edf22aa044c8528f81155e3a1456882370492124c25b83ff1882428c47882f90eca247453f818695a7002c0ba90a095a3373c742904910ea27d2562c4410492027a560c1ff040204a255ed0510dd6412a55ac225044e095414342b186720ac41214aab83fa08040ae4a8f836a1b842968a44951b1f24565895b0b9a19dc542c1b50dc22916172877c947b1bac0f94a218d562a124e4c7c90f251066041909c856f14dc15b840282f3001c00186770a6a05e215bc78302262b144e482b70e0a3e3215bc1130f063e345108ac513921e0c089811707e620fc40a8083087a28bc20c807b00fe0ada20ccac51392205421e878302f6002c29b807b0d4e07cc3e481b51dd61bbc37082e5163a1df4338866909561062517c783217928863c1817b0016020c85e86a70d1e1bac85849c98f0614f485349978dde454215bcea31dee) (ReplayFast.packedGroup 6 0x2f1e87189e117012f06000848d177f121424747ad8dde12c43d649fb8ade27ea5d2c5d30a4a0f6a5cfd08d049e410a5cec53f0f352e6e7b6824b1ee92d761248e7b088239f25a4c2491c81204e73788131cd92d0e7ed8fe50892393a275c4eb07b523d62618412843323d410c45f18be2123a59fc2d505752cee763828120292a3608a801f0ae22a32408c6b7012232e432083da8c4f02143474163846644f40b140638d660fb411a8037181a00340318811181e1b643dc438d8c4e0e340e84b378a462bee230840e8d77152435d854c95db15bc546497b87e215121b4c01d06d122467f990152016125462044fd89fa22444bd80de95c71bc429e4ae188861c5a546ca8d0a912b56891822e95a70014347493387c217c41ed45e185ee0bcc2f0837b032d00f601e893295a300f457d4ab5807a2cfa546c03d15a529d601e8a7494bb00f455a457d807a15f250ac03d1685283e01e8ae2941b00f456a45c1807a17024fdc03d15d90eee01e83ba93e300f459b49e1807a2b821a5c03d0695275601e8b5c933f00f450a494d807a2cea498c03d15a121d601e8874908300f442048e1807a2382483c03d1261237601e89fa89fb00f427e4631807a18c21dfc03d077d0dd601e8374899b00f42664293807a0a4a457c03d1981227e01e8ccc850f00f4143428f807a0a3a448c03d19190da601e83688ff700f464047c5807a241a1b3c03d06cd1eb601e894c80ab00f402a44a1807a12820e5c03d039505ce01e8172838700f40e14485807a1212390c03d237d0fa601e83e887b700f41ed4197807a065a1ecc03d0f221c841ec4791894e12323adc03d006210d4390cae1092109861708bd4826713cc335407384c201cc0b3834f0265184619b82f6884b0284661440787d61a7c8b843d98d524512105c683084a103a0a3c6a3028d081e2258ac883d700540ec40b78d0a046c572856f0a961fec3f780b721f500f66c6803d0416081c0f5805d0e4107763b287c4823f000c1ec40b78f521e4a02fc01303b900f66c6807f1a7637240f58721080e02dc01e861113aa047c02f472180f63472387c57306261e6a05bc1eb0e1e1bc405b848e856f1a6415b471f87e2450a387c0b70e1d1c463739152880f003c38884068a3310f428c4711807a184233fc3ed153519ee21e8a8c8ceb0be407c466d848e16968e28230890f219c4f0405f810e19ec33f801b00bd120e000919a885b448411944078416081c00780aa87c71a948a543df8ade133a0cac4af03290f66203854a87a3115445742cf848a096621e809e847b078c13b42098d5a1ed43a086da840b08146188157165908160ac81551691078612c86ab047903de1f69164814b137c210403d87e60f6433f867507c60f44052829b052a131c388871f0e420fbc07b82050412120c01e81e1001a0d9410f82f3038e1eb43fe41e1800600f41f783df07b20f8c1e8836505de071c11286a703c108261ec83e3014a0a6c38886750cfe0fcc4cf84c6840b03dc1f183d9014a0a6c38c871f0e2219d433f83f3098e0fbc1f183d9052a0a6c1f9867b0cfe08140da8471085a3142102c00107de0f8c1ec829514220f7c1f181e1a2e209da07bc6750cfe0fcc05284c707b20f8c14a88dd01ed07661f790f481ef082c10283e307a228344f8802501ba13e415d40a587e6029407b829114ba0b3c2438209016e0fcc1488a5d03c21d6c2d284910cda19fc006802b03b214223adc19f0236450c18887b105e5082607b820907e60a4452e8487059e02941ef83e30d4228440ba82768e1f00f41ec83d106c916960bc8ddc841303dc1f9829114ba121c3508208890f0f641e884870de20d9401e420981ee0a44167917081ef03dc1ec83e3052e12dc6ea40f787e619fc33a847b098a1c4438f80f70352082c1029171001208242d282b501b9082623d866d0cfe1404507879081ef19d433f83f308f6131c05284c50e321c7c3888291092619b41e88b9b0e1e03dc3ad85030d5e368c13d83df07b20f8c1e8820904de2244679889f089210f436f8de48eb71ab43ad470f8cea19fc1f9847b098e1314148827b0926082c1028b9d13e2037c018870f1b452e76249867f0cea0fcc23d84c5098e0a440528b9b04f613fc6d182090e1d2e6e23d866d0416081433f83e307a20aec2d280dd01c600c4280470f87be0f641f183d119e6224408f889e841309ec10480250b49082610582090e1d15f62bb857d07b52e4e01a8b9a84d71a5c1354b8d85ba09da5c5c3a906c90d5e3f8879481a30d5c0684b7784aa0c0c57fcaff044a1a0c120800705e52dc6338847696d71a543704b678b021a7c3cc4b65887a1b825b1c3110d421e62589c11b074e2c4a5b0c5cb03392d760108b2b120e089a14ec335053a139a304c6b50c112d6e35a833516ad2d6618884e696af090416b824296ab302c166882096a70e041b24b4f86a611ca2e5c5cb0ba215225a6d0b70eca42d25a5cf2b1e5e134c7944b458efe1bdc8d341dd8d2e07725a1c5c50c3e0f6a488cb1503ea07dc0168184826f18841c481d1026e003246ac8d512211a3634186890e4518961f7868d0d0e0fac392872b0c4a14b42634b41870a0bd259cc2df05292bd61f7800c92d31a8c111493386222bd22f4c5e9125f0cdc6b748cf828a28a22f4c31d0b76376c2f48d571556222c89d887f11fe)) (q (ReplayFast.packedGroup 6 0x33c40318dc70402080c0fe86b3028605bc6d08247008a219489d815f02ba161418e8439000200c41e887bb0f7209cc0fc835b1471050e35983bd19e205ac6b7854f0cc2161421c8433000e00c42688d3910e219ec0a18d5689d713ec2754143840207fc0fe87bb05e607e40a188ce8cf708040ff820303fa04a4440886110de223402280c904560572330c54f00c6371c10081fd02be222c43f85811582355a1dec0631b8e0ef428ec2751aad0ef60318dc7005605ac6b7820103fe07f434f8adf0a9e04a4440888d02be161437d416b822e05aa191c201040610f422a804d1bc60914125824f1b660c8c6d043b9a38601320b5cd8b00c6371c0b5801b00f6346a0b5c0631b8e0fac8fa406380c635bc100820302d633c41dc8d5715ba220443083bd18be37321deccf10402080c33d804681ab14a406a43b980c607146b7416b80c635bc0b581c5862603e20b5c16b1b9a17a40318d6f02f2355c2ac8add110a22dc47983fd01f210f4220915d05f2378c6d082170d4e1a4c415416b8bd2018c6b781c51b420ef445383b91aae378c2ac8add110a22dc47983fd087a08d46d98249042e0be40b543bd80c616b46b741c587da018c6b7802702f21472031c0631b4205e410081fd077a355c56e8881111a19843b881c51b991dc600983ed115919861de8d5715ba2214479888110c215640318da10402080c6788951038201140238dcd1bc6091421e86970d5232aa1dec0631b4205e41de8cf112a237341f68cbf00620f1e69c807f1b150ef60318da102f20ef2031c179040207f40318cf10bd20f1c6e6858f02be222c43f8add0cb2355a1e3c06319e205e41e3888b10fe2b7433043c780c633c40158179040207f40af85850d6610e421e83c711e61dc21e3c6b300c633c42c283b91bc600ac0bc8885155622fc56e8d5709c60f1c6e98c7b1212145c6f782a71a712b762ac8ac0955700ac3598439087a05e4477877187fa1564330c7711aad018e0bc8201040607f433088b312a237340318db3048e011410b886505f244ec5be815c92a3080410181fd0b1e110c0af804711ab217c44540638402080c0fe80370d6e018c0af888b10be01140238245049e10f41208de3046a1a4c3d486e080c705e41f982010406161411a843d00c6011c18e886522762aaa330c201040607f4430888d008a011c0af8247087a110c2c28db3046a373232cc31305e5138e0418d8a878f314c6d943bd8bd22542154cd39188e124c397847b0cc20f1c1de86590402080c56e8dc718c2378c1258447008a219c42f88c511f208bc20e82a911aa138a630c6ef0d4a1a541f7868e95bb08041018443008e21844778adc98bf110c02348718bd233c418e8201040613444388def18be23148978867010201e40228dd31a36091c2788da11b9a1eb44148dc698bf0c7426888711bde17a4678808100f2374c68d84f11b9a08c41238da10f5a371c2218c5e90e3080c0fe82a7223221c406442b98dda0c043b082db0571317e1008203008e1f044144c5d861e03e2158c6b5005e0ac45ab819698b700bc1584c598c7e18023cec4df0f3900fe19a803e96ef046c01e4325864a2dda62ac43b159e2f1a629c30500522e0c35a833516b60bdc3fd824298a3000c0008c4f8d662e4e2d1854d0a921d3e21d8cb90c82185463783da8c9b1acc21d87bb0c9a0ea43a78c9e867b1acc2d683370f7219545c9418f867a05640c74bcf832e1a0c1478bcf044d312e1d287c486970dec1a54c458c82148c1ed4c439cb6403422390129547191c52e429f8d2a00541dc8aa308220a7c2e2861d0c8e2cdc1ed461f8f922b2c30f879498830e8c1138225069a1f12545c6a7151530f620086d08b5716ac2778434968f1bc445784010bee123a039c3eb08d200545518073168d30d65b085d10a3e2d3a3acc6ad0eb130c60358a20981b0fbc0984bd18a9615242f6859507b50f062b383c083a71a7c3cd801f02260bd40a7838103a5146e24f8adc81ab035428d4ba78d6e30323bac82d0dda0c043ab877517a12896295847680971f0402540a9815211045d340a9944a40a2027c04f015130be2c28bf797ee0ff2059c443048e02ca0d9c4d3036530ae1248216847344bc45d841d04720fea1e2c449049e1c4c1e24c25887632e439042ed880a0bb260fcc1f05e5308619b80f9183f1e242704c1d8a9217b40b94c17833e283c5934b1d8b422c720b8c3b502e1303e172834d032d077e077808d03bd300617286d516891d6641686ed0eb117c637885f080a714cc029810c8c7b0e8c17941ed8c7a031c39b81ec87970f2c1eb82be97ff15a4590c69f1641214e209885308152fbe2e383da807b00f48ae46df8d0e1a2c36f86db05ae2fb61ac819690b315cc46b461383fe184c42c815097d70b9436b8bd4970b1f4c1ed4b1196763fca584c6850f250d6e1ad85d722b505c632881f482cf059c0b84a4b8c3a14ac1ed44258a5e10921c4c00f00ae0e240554a3994722c24527815b14952c260aa8157170928e65888a3902b22c225f3d04921460a0476f4bd9a142428c3b290a497af148c8ce4bcb854e3cfa5e4c24316ae29d664c82f70ff70dec1d2819686671aac01983330d261fec55a868e8b7f16fc3e24499850212644b4c76504b90c8e01080370d6e08fc6068b2b12d20eac53a41958cd61a6c19184850329) (q (ReplayFast.packedGroup 6 0x2d0a31ac029048507fe10181ff13cd01061f583ed0c0a01045ae8e9280830104021898c8a3b0fac1f6851d0c0913d627a8756873b0e740f646238f960f6a302c6051026112422190648c0b39b482d824b207917a67238b491c7d16ee3198635175116362dd8155017e1cdc2c68f4d1c72092c58745bb975e08ac61c458d873a1cdc0f68f4d1c72092c51c4155943a27cc4ec8a03073e05540f64543848e0924745451d8a3a2e7c740451d848e0924754418f8242063a27dc6351745138e311870d104113563f98c0a897b0084470449d8cd219dc2d7444d8fde2c22212cc1f22a90f463788cb3153e438c2928b46878f1a6432d420f841e30b21dec6b315c50ee612488cc870b0fc437b435da1f61ee43db86ad01390cee00086410c8a0392199c7c90d0a1a240da86e105ca09ba191c6e912fd0c3e12890fa86171bac26742a989ca1e42141c35d115e13a433542578f721ed41d4898a84a32d5c1218c990ff508b61858a1a8437127c140895f07fd083e18781f998820bca0efc2cb03bd02ae0558cc90159068614884bd056d05ae3f98b9c82cb24e43cd415f88a20f6a0aed19b036a14b4457414582ea1a3c359847682571a0c3dc878905e5049e0bd811f888203566178422819b13a424640c98d2a10e421b8b370d2a2a8a02fc5710a91013634f856f0816047c8cd4047809a371c06a8cf1008e161402f4047819a080406a8cf1040601346e38443008e218447780c881ab01142dd8dda819b011408d8dda819301145fb8dda80bf110c02f4095a1c612c4031c6850919013634f80451bb615bc026405f8402080c20f87c1008d01360b58d1b21c6138c6e940458402017c6b7804d03fa03246e6815f227623fc445887f10be223c43680631b8e07fc1018709087a033400f80150042006c6ab8cf11b42346c4968661008a083c34f8c6901290336100805f1ade01340fe80c91b9a057c89d88ff0e1210f40318dc70a3a080402f8d6f009a07f40af888b10fe018c6e381ff0252153c128405f80c6371c1f580cd00be36cc0318dc70402080c67880d5003e00846ab8da1048e01144328867110a2314496823101b70be422640d5822e018c6e383eb21ee0f1a02fc0631b8e017c6ab801f07d6383202fc05f1b420cec08b915c814f045c199405f80660cec35a8241048a049a026c0c91b9a163c6b7804d00661ad424e824500be355c05381271b41029e02680c91b9a163c6b786b50066127419d858504ae035202fc0c91b9a163c6b7804d0066018c6e383eb003e446a026c0631b8e013428e8201019237346d980a719e2017c6d082470406011443288850b1e35bc33a892c814f03246e6858f1ade018c6e383eb01990196042800c80bf01346d980c91b9a163c6b7858500c6371c10081ff040600840b781db0a9e036c2f48027114e355c02f80a702562cac0a2841713c6019451841458bd2229c05380270c3a08040ff820303fa05144e689dd13ca05942918930828b17a445380a7040207fc03280a10a5e060c51980d3045904ae13d8493040207fc10182f9043604ac0388883014221b404a8d1a80bf16142f480c91b9a163c6b788a71aae153c0318dc700421a8c10081ff00be051c49e8be31bc61e2c122826305f21edc0958823110205742a184170f0637d48a687b9106237bc5e78de90eca1ce206dc04d00c6371c0b781db0c3a1a8c0648dcd0b1e35bc2c280db03f2051c49e81a103060a0c0a2838503a10a0e10081ff04062734518852f05c6105c08680d3146507e667880631b8e05bc0ed861d00421a8c0648dcd040207fc10181fd084a22ac4e689dd13c6111c20b8de313ca2cdc32785d107b5036e0648dcd0b1e24ba026cdb3087a013418e85e901b633c2026c0c91b9a163c6b780631b8e0fac02680cd802a03320aec0c91b9a220487688bf02ba1072093c20103fe19d410b8ab7024d05760ae8d1b02d701ec6c5415d8192373411782a109a2018c6e3910b1a7213545f98dd30f5a37ba06dc0c91b9a163c6b780631b8e080c3368da101b6091459582f902d631746ab40db8402080c1dc8230809b33c421e8db300c6371c100820303f2013406d886108ca17346f184e31ba605740648dcd0402080c026885f11f2107443388c5045e24fc0318dc7129612bc6f48b03018a0aa46f74235805a23a20fcccf1048e368412280c91b9a018c6e38b2b05f205ac6ab858f18ba35ba0b5c201040624b402388611101036e678843d0402080c026886101b605766d088b3019237342c78d6f028719d410b40db8192373421e820119e2080c026885f11f210742688867118a08bc150858f1ade018c6e386a301b600b469c84d517e6374c6f786ad161a1bbc3b0883503962f0206dc0c91b9a10f41008cf10406013442f88f9083a134443388c5045e0a8406d86a70d5a11dc6f7853309be038469c40db8b0a03246e6858f1ade035608b8c5d030a19543dc40c980c6371c10081fd02d635bc0a1843d08aa115c2298de319e20c8c431886510ce163489d893f02be05742c2831d0d6603246d9824b112e1ee2064c201040607f40488ba7150e134415080d5019234e406d8605139d050e0b58d6f0402080c0fe83bd19e2050c35b8037046a210c2c284d102be223c445858d10be01141228241047e0a0c15080d50192273c06d8d38828736cc0b58d6f077a) (ReplayFast.packedGroup 6 0xbac18980710e4619540a286510f4224420abc067102e0f1c34c879306aa01641c186e91102055c39182e106c6065a0abc355055a45bc1f8800900160fac00283ef0d160e0c45582c50646081c1d4823f051e0bac59c80710caa05fc0c8815700810b1630b85fd0cd2131a156c363052508ae47384291019063e2d9818e840f0ecc02a4201936a26cc4d889a5131e26e431985b30c161cd41b841df80121a2c11f89bb138e270c4d489a30e6a1472077cb850efd016634c88170f261ba415b87250a5a01641f783f101de051432881df12ce188a0efc0ef056e01641f783f1028a0ed432886e90d32205c39282ad0f2600241e3835506f6065c16d82e701c207da0a2c3230c2e36d2077c699102e1e4c15b86e90e4a14b402c81450012002c1e3820103be03ba100c6e9102e06240efc7a305d61ffa0a2c5c9028a069e30b863f07b503be1e38699102e1e4c1aa82b70dd21c9402c81a7032203ba0d3c3f10dd2205c0d381df0ffe144400480e501be0b643fd41df87de185c1f886430bf9069e004832317e20ab41bd83a901ca037c16c819683230fc41f685c9198e05163d0832281df01641f683ef056e1ba434c88170e4a14b407785030289056e2e9846e828b01641f8800900160fac1f6800507de0adc3748699102e1c942968493078e0be43c9830d062604f417b8363156a07a4431877905ca0b6c17386bd00da189426381d50c2e0104078839f028a055c0aac41702aa27020abc9a7135608ac4d0415587d60fb420b8539137d05164da89b30a7226da078c3ed07d60014004806d03aa28e40788205132503c61f583ed0a861812020c3ed07d60014004806d03aa1e4451c808d01e2264c4c889950082069c05440f187da0fac0ea8205008618145ae8e7e81df0164345882f0f75019e40b89c880b3205c4e482b700b20c8c30b83c7102e1ba43ff837b028a1a64392852d0f261bd43eb83f503be31141ed9171168a300435987a70f4a18a432285f7058a0b6c17380e3062604f417785c30896070c03380ef0e3a04e40a882010aa6155c09081ed107a20344b9897912fa260406b893501e2277464e89ea81e303c428a8191068a2aa20a8c15102aa2d4405d8c0282ab02f405f8b1e82a328640aa89fc8273249c4eb89cf018e2742077c1510aa6155c0468121027229f453d8a7713b620ec07741398cb620ec09c815b06da274c28a8a608273273c5238a4101df1454309408d840e109c0ad81591451019e07187d70dba054403382070b1e3e02033c52d0fae1834077865f0b6616e42de806714ae276c046813881df0f6c314815707e603ba0a8c1510c9e290c0ad8a6282af28e423784c700ea055c04385e9027219846488b5e83db2bbc5838aa1157e2b341cd81ec81df03bc43f860d0c162a840ad8acc81df158448d892308622604454897d101a18dc320879f01de2c1c64b8acc8f3f289c64b8a048c832f140ad8b188c6f2f7c50f80ef15ed16c603d8ebc80b31a6440b87930dd21a6402c41458dd21a640a2868e873f3eec7e48fe31fbe02cc72941458dd21a6440b8793028a0dde3cf87fe828b0f1c189814483ff1e7c1914145878e0dec34c88170f261ba439283770b0a0adc2968355028a185c3fc85c303f60bac1778363032e0b9416d82e7089620ac0c18511073e3f442c28a3902b6056451d917103fd0e7e2c2882b03f61a6440b87930dea1f5c1cf84270b620f6c3148f850bae196c53189d314c2299c41d85150b66184a2ebc1210c9d16c62d885d302ad144630b864122f9112e32a85d703d2248432283da873f07ec41581831fa1055e0ab815b02b2290451f8a29073e291a0abc427089618dc0ab865b14be2984533883b0a22184a225cb2f165a2cd41cfc6330a2220f43094377856e1ba434c88170e4a14b43c983c706aa1bd444081450c2e077c62284a107b6190c322863f0ffe170c1fa86cb22e22d1460087a7058a0b6c17387d705de070c0ce81511f0a0ddc0908af915762bac5648a99073e112c0f6437794b6299452781ff845641f20efc699102e1f2c3c94151996a07fc65b8bdd1756304453c8af1107a0ddc1a2839f17f605420a2c6e90d320164191406798fa2f7c53d814515fa019c01d8af703be287a440c313078d21fe306860b15ed21c6417832290df27244a781b490db1acc4754865866e169c1ae430f89ce0cd435a830e86bb11cc0cf81fb0f160d72326c82d17150ce601a83ed066e1844359864d0d1d0cae19c832b032d218e183830d032d20d60078a2090571914488414b86260bd42b980ed0296101430d8c3a9027168c27784e50d660f6c5d285cf0872001c5e847db8a5a2c6a3d6c0310999084646f8c8b0a4a15f209ac01901e604d41088c268f230fbc4718fc68ee30c1c19482f28ec3036445784128eaf00c45f244f58cd21bbc27a4747804a03fc160473d91ee447c47788bf0e7308c41b7cc75042d0c862208b02850b0b5c1d58284863f00dc35b823e8597205c40c84ca80b7137c5f982a711821d4c39e40498496111c2c78709013e23e4190831f10be443c485804912ea085c36382cb00b60dbc3ed40c988aa0322130c8170d3e103c15b82610e451c3640b91e28e170b1c37885f90e151bee06f874701c119ee1f883988cdb1a7c5764661848e093c7be465b94d2056c524464f82ae05645984417882e)))) (q (q (ReplayFast.packedGroup 6 0x5e408d906e8a4315942ca85468a3b1bc44ac445388a6164c21c40858d3e021228ac4b1188d14464308a4c8a1b0b8c16044ff93de3c2a27dc453121d1306260840c89ab0f3413c417b8fca30a421b408582f6021403f84d4810b0214041817b82f6402a042c085114a05ec848408582f6021484744d582f63cc2263c20309fe1e02262c1171f9512e6001892a88df001c07f8747074f0e9c06e444b800e10ec2ec86fa88632a7479844298bda0f6a213c49521e60fec2a7843d10dd10662a78040812f1f2454587b9075e025a20bc6af07da1f8a1e3c59908650f06359803717060cd45e44269830609a4132819682ef0eb40bb42d985aa0b6435e436d8c2a31bc1b641f983f20bd21dac7c90d261a9c07d86e10a6211c21cfc0370d6e00545ca8457073b0e745518436873b064c567439b849e085a104c68504110e3e59e8040870f1a4c4ad417f8d4e05fa1c1c6ad0ee90cf608b833c86e313cc3ad41a78d42069a088c69302210ce608b833883a716040e9436d806e20421b4c5f712650d1635189d4863700bc3c243058d42241209ac3ef026901963438064829704540a542ef8ade2c82173c6930c3d0b8601a85aa85bf04541e042c58c2e2f5a161c00b0c4d0ab618d8368852b0fbc4cb428982260c1211fc6a5083108b61898b668457006c54f41e78026079a102c6931595080e27f87568403044c11641ff870213520fec617188907de2e68a4a83db045c30841df8d6625c20edc0451bb5070e0238dcc834f006443a41918f921a4c3c983871595063e3dc86490f69060e18b881f03c505fe2e6856b0b46116454589f1184a001c2a6415789860a440ab827082fb0a6416e8b7282bb212418f4157828e0084351817d03b61e3c394872b0dce2faa025c4470496012c52c40c9800e000c35480c882ab103c353815d036a1f243348a4516d5054624e89e0828b020c85541418f761ed4360849d0c9604862e483da81d70a04556409b8a5e132c262809b2335035e040904a818f0a0479d40bf87ae074205dc64707b6166428040a98b8e14cc1ed408f875617aa046c7cd032d019e1738b0a80b30f5c15d40438b9a1e62020c8170d321ba43c980590082023417080430d1e1b2c3a24043878e016404682e10d32205c3c9835500820e0c0cb80bf06960e9c03380430a6a023c3658b44811f02341e3805905c21a6440b879306aa0e0c0cb80bf06960e9c033804307521ba405d814113922c2a033c3c700b20e0c34c88170f260d5404682e1032e02fc1d486e901761b4c0548bd4808701640468699078e0e0c40b879306aa0b840cb80bf07521ba405d80a9102e1ba41e3805907061a643c98355011a0b840cb80bb0086019c02080bf07520c8c1c787190dea1f5c3bf86710a1a19a433b917123ba03ac34787a502a20ab42e181211472060c06380d71d7a023c0a28825104e1cdc27d4145976a2f0c2dd8144811f2dd4552808f13ed02fe374881711e102ee1d983a50ffd010e02c808d0d320f1c1c188170f260d541708197008620cc054c6ad0281010e1228059011a1c6434c840b078e0e0c40b879306aa0b840cb80410dd21a3c365877f0ce219a433b88310d661e943ff832302a20ab42e181210306123405d86dd017e091403a813900fe081402180a91cb905461c1831b11ae0a545fe85fc8087010c102408d902e2724046412183d219540138071000603840e18645074e07da078c523188a1c8419140eb83fa080c4f640bd874a0152046c8170dd21a6439183c700b20e0c3c983550f9602f4046819710620d8c3ff40d7930a261c21480d702aa2ecc0f68a53031e2e1a063cbaf161e2de41ce8ba0817f038c0c182ad01763bf205ec4a909660f6c2fb8870811b016416a875905be0b74144828b0d32205c3c987cb00821ba48b8872304f60f1c07883f3097e12e41ed882f0ffe0c8c62281a70c8a22ac07182eb06260bbc34781c308961acc0638477007602ec36e8a39011a02f477d8ef904923bfa05ec13902a20d1407540bb81c6055c38e813902a202ec09080bf0179055e071808d02fe064429081b91d5d031e071807502ae031c05d871d011a05fe0bf8a77233e29020bfc5d70242329205dc13902a2048454a89e501762ae2063c0e3018e05fc38e813902a2048405eca89017a277a0bfc0e3011a05fc0c8c139024205420bfc521169606e475680b91d65031e07180bf0e3a05fc51c40bf8272054406380bf024227720bfc0e3011a05fc745818d02723c5c0dc8eb282ff038c0bf81910b1a092409081391c5d06467188e8109be39f20bfc0e3031a093c12581391e35055e36e8a390bd219845cd41458b660512078c6990dd201043478699102e1e4c37487230f4a03c20aac60b1019051641e860b045503c602c828b00821a6440b87930dd207ec34782c503fd01061e3805907061a6440b879305f21ba437a868b07de00141f683eb001600241f8806702ae05fc0a2858503220f3c170828b05120b5416e82df0e4608fc03882eb0626124c45582c50caa0c8c0c28171058201042db82c301e2077c1cf81550401081e3378677098d06461aa819706960ea43dd417f8dd2200c3ff86430bfa19c430b8723105a056e170877e82af056c2958ad6828b205c1e386990f260d5402c83f1001200141f783830dd2055c1d3828f07d20a4c0cb8b3905c2) (ReplayFast.packedGroup 6 0x2f4164475b93f60c3a3acc54f24091d5e00a874187e227ec574473f802a19b2025c18d00951cae1f8872b0d1d1ce687688bf083e2804118472b823618dc87d84538f6a1fdc5c5443b93922c9c30c87ef0c0107f62d189fb0c9e0d0422981fd08751c864a987688383070439f808886e711241b9471d87de28f22f7c6a712f61a440e388170f9206d41c781e30dc21de41a5837b06a21ed4418819688cf2c442e942cd8bde0b32231c46708c51c665ad86b5066a090c53a82f28c4b123c6028a72876f08c44628867112618920dfc23108820eda037c1bf00dd17462e885cd00dd1b6e29f86ce8c7b044c31e811305e911b63e7846d0db5048631f81208e2318fc5f7464b8c962852373c07f1f451b7689182308daf15942b446d38a96283c2a64651888e4414044459b810642422c4c7831f1914e604084a58f0642c2128c081215100ce19a86b500661294128893a87a70f4c30a8db5031113962e5819a88a31a7c2ba90e2886f10dc2848cb30d0a1bc42cd4437803610dc46486850d9510de37886ca8553114427282a9086e14e22b8c38107460d922b4cbd10be6152a2b1c01b015501661d2805906c906ae1c081aa881f1a7c2b7834102e6102a031c5710ac6194405585330a52018c20745638ac615a40cf85c1170205cc29cc685081d104e20684130a4a1622274c4e90a711b2e2ab88e8886f00042468689086d1abe83e82a71e6d1a962e685c703f519862f68bfe8cbf000c042840e8cb72c4c0fa465582e2038a1b9c76506e519462b180e88c9f15bc2a346498d66204c1af46338002297230bc2dd12a9166e115801b09622324247848b0a4a1bbc284444f87b6113c5e844c187b6166c260869508ed130600d856909810d0e1eb82dd0685166e2b489ca8a3f18bc46a8a4c86e70224087cc770c5100d637882a90062135c279853d18c60dcc1b8863f19661a0c01a8adf021d13c635484550d2a2a12231c46307b51336001808523350bbe177899f00990f4634f801b07a1043e37d810f18120f3c5f4425d84920972241c4b30dd614d424684e501d1067628f8b4f033910a6631861709ad00d601a84f305c2129c21a859b07b5105e2b7804086db1ad437285a306da152212ac49f07f5024604884f10dde1234249890704aa105c4d784830d5e0fbc21490850bba00f485e90550d1e18145ed4091899a00ac04884170f063a322ffc7831e7d0f1e3c18fd884ab024429b8417090613c437785ff19660f1c12a863f0c6517fe048841708671e0c84d43d9918a02221e3c4f11619095627886af0dde0f6412a866b091a13d425684f10d5e1bbc1e344298f0602421ecc0910a6e105c27886af0dde2424219802b09022c3424686170bfe133c1ec84288c8b22d479b46418dae266a2e9c49f0ba518de17b837b05e5174e3e383fa812302442ccc6ef10a902463228091216513d632184f481231914266802b1d12024437786af09e21234249844917b623bc45f89150952191437784f1120e41f2254c08912ca18a2214c6670c7e11e421943938e7e2f6a074c5f30851024627886af0f5a19045fe83d90c9e18dc25784a91e863bb48658599012224242199087005610f4748847901d2092c2e983930b49166632086370b3216a4259c4b30c91193e32786ef09e226bc586848d0be617b425483db0b261522327c4f10d5e1bbc60a8b0d091a113c2f9864989520f6a320c6410c8b13c4377848d135e13c435785a3086614ac58685f303ee2f42320c4f10c822c321e3c2a906ce0f1c1ed46418c6e185c20b86af0f5a17fc32184f504aa407c03f8f428c6f13c4377848c8c671a7c464441789e2105a314c24b0d8d189e1238216818f3abc0638f1c882f1bbc1f7848d0cfa105c1c14483800213321ecc69107de1c4212ac4f108aa1a5412a84831565095637784f107b1094e12982550d42210418b8196871303fc1c44625949a063421e8b7f02c1188e25782830825074e1f581d30b0208b40898313154e0d6c20242ff840a0bfc4e4461f86260bd2309c81b0f29184616e8bec8c1b004c111460b82360efa2c4c0850d0a182c2808589183a152a305c0851445162622785cd07b514c62c4853086db00dc1b645fda23e44942fe460591de23dc45f911f0bfb0214124836f86de2fe22f4c2f9063a11ca2f0c39b10ae29622efc24f088e28d452c4127849202142dd873d1206049a2ecd0f3092a257a2ebc5490a9a1a9c1f8869303e62a2c04b87c90aca1d044f8846b0db5074e18981d28b7b003c57a45bba24a447c04287388b7331d411841cf8bbe073a2d9c02f04a107fe34c811b062603b442c857308e60bd40ff87a90f2d16be042868308032f24179430b8c3a22c4200830b092116ae1f691b680ab0d4c02a458d8ff22e2a2c4c34d06a211ca286c5c70b5d058e1e7850c818b1b9c3488588818712dc62340c18182058c06287668183030448180c30841030689280c1046515863418335006e2d5c04285e119320bca105c085000e000c25890e3045615842458411041631bc22884f309de21ac1ed4561810a001c44f86890912315229acc05091e12cc1ed452d8a5a14d4353905a8a6b1a24042800301b214d411584b11966155c5df45358a6a1a9c03d8ed28aaf0214871822b1966154e22785cd0a7313dc1ed45358d4e3fea296c6a70a5914c613681968a5b)) (q (ReplayFast.packedGroup 6 0x69224cc02f0ce507761f885450cba05b6035836c816f02dc801416787d61a7c8a840c587d61a7c34787b3105e1fac4578792816f07740628167016e05b480784990659133626685750ea1143634f81130b020c4c30f863d16a61e6a24cc3eb0d3e1a3c3f08b0520263fcc263850d022e197480b8497800e092400a87650932403402d8ec7092e3c3421e80ff099a15d4037450d87d61f8458290131fe6197480b82490a19131e34f81130b020c4c5c4861e83bb03140b3869f0739059e05b816d018a403c13981671fe6404c19687e1160a197480b8249098d059e7f9832d2026403c3f080cb160a059c32e8525000e13ec0bd819b1cb609247d18f5d03ba405a2b8c76514a11496124901709323b1c00d8a210ce5113622a869f009a113423b80030a562da222ac66f0cce1804290444d8d3e01348b1845515c910ee29087cb089902de0b680c5087602da286c76509323b1c8068aa700b63c32263d00d1886125a05bc3eb0d3e1a3c05b9010892f134c3a440b78d3e046c3a080b722c62b9400a804d08ab167c2ca84770ce2180221dc5a901890d0e01288e882db403c0628343065a3fcc3f0869507d645540b6829f07323e8c7ae8695201a405c269849b11f201f442f8ec70036055421e84690946396a1a1c0c507d61a54347834320210f4e3e08a4c873f095c17b439981f207b419b837b0ee90d0e08d856f22c62b9431f843a853f0a7c183c4550efd0c0608d90fb0c6e1dd20d2caa71cb504b634a83eb016e05d2065c11706710316065832d201640440d280cb018a3fcc505812d097e403a11fc249073d04b6035812c834b404406280cb1fe606941f8900f02362194806865d1f460f4c17f82751eba21845888673154e236c72d420988862bca0d2c343201d038e0f6833704ad03160658ff3018a038c80883f10fc6403c809808b8492403480b844109a61074045884b11f104b62d1820881c740442d18300818b284c0658ff3060e1a4480787c907a6038c33d863b047e0694002843d048a1cf41fe83fb0a9e124c24b89c9040a0314764838d128e231a071c0cb20221f2434883f10d1e04b42cf85950e5610ec19483310ad6038c1ed846b0eee06d2183ca1307da1a441cc830720210f4e30f83130cb215c40f143078b46025c3724301823608260cf81fb0d7630dc3a7886d182a19a40158478825b025c0cf40cb8196402a093c4c701ed032e7f9900f060e0824065850d2026092432e849506024032065c209060e049c7f9900f07da05e48098339019615641e980f7084a0c7412490150c0a04b442e8b111cb621e433943d38492405480b8f5d093202047638f0d002e30c2065c24902f2405444890f305f2032c47743398b5a0cdc095833884130c1c09382090a6e01042a7817907a6404c7d186e320190f4e1fa8009102e010434c86e901f20cdc189878b0f720f4c36785b70ce2187415b815b0e45109e00b8a20860f049c7f9900f060e109c3e48525105a1cb43da8585063a1a4c3e4900d202a1ce417f4525a02e1f24806901509a60bfc87690e7093616147d183370f7110fe33e9016884f0c1c80783ed02f219fc3b8867d07421d54199833d0cba10f417f88611cb63d742518fa2860f151429b86910f92205c1c7879506c60c1a1d0c3130c3e1fc40f14127824e4042180c441087e315c47784d1122a2ee418041d380821cf442d4127a016403c0e98ff3084e149416d850d105a1a148098249024e1254806871318ae22f426883a0824f049c815452587e2452c34786e92016143680a84952026403480b84d318ad109e80782db20160d0e32e85a300d61b942a4874f006219ca0e9c1d320210bfe4778945084d09d624a82ff0a9e17648f5880704df0be40f141f58d260fc40ba857301da1fbc4e441d3a01e0fc44bd86932296074c286900a81c7046c1f886930f920ccc35283b508e209bc33485250a5614cc16b872b08760cdc2b981f50686038c011915683a71a4c1f881750b462a2c3fa819e82db09d42348166809b15bc026816d081618fc591413182ce04c40e9439d802a0e722d4c1fd2021158615086df087a10b2293c31d0cb1143608d83f1202a403480b849509a62114283ce5b00fa19cc5538ec6860f1ba4020830710c61e2c3bc870d0bf60a4c8b744bfa02a404c808900d092a092408d839f8e7a10fa16dc3f107e9096e21e8a7e84130fb41fa40a7866a1ad41f580370ac22e9c5ad839f22e209e41ea8c9906b2114c178403f8f921ad419a80a7007e063c24e850d04122a1207ec6b50f6a1ee40c7850701fa090c24e850d0c6503be3e486950d6a00dc54180ef1562097c2d4825b065622bc0c840ef806e2acc541864708aa1adc34f831f14d61b8416d8b250e9a149c07788af097e102a3c8c03707da25342f5c56122e10cae35a832b032e17ac5434401866a10023c2c86305e904c61f581308f030054359839d88ae00ac1ce44398b1e012a1cec39d08711dfe3e486950d4e0fac347833316d60f541a6845314dd1dd653886a70f92114a0a6c313029909a626f82a715a9059e089801f07d608b432c83130b0205340b3835a8307060c13481970ef203ea3b3c91f070d190e10281ab03c50b26164854c8bbf004c5bb43418c9e05b41a08a8b0c86072a164c3f10bae07cc3fa8a8a83c3110c1fe41c98bbe07242f040bd83c2) (q (ReplayFast.packedGroup 6 0x3f2c553855f1c99053600f814d025e1bc400b8142829b04bc00f828b086a066426b8229082a054c00b817915ea00e42c7814d223e01fc79c8ac518ea30aa0ddcc2122a9066609781bb051505360bc80170de2240c47b849b09a212342488493096a12ac2fb83ff07b6153c0cc814c8377047449b807f1e623c14606855f1c6504be00f83d1025d050e23a8958825f007c145812f086a06ec0df81430b1e054c37883ef212a09240258e83154e09f4268849b0dba2b5447c831d0542443c237899c84fb0fbc3a58aa68287007c14583ef0285030e061838282873f2c262909521f22a9c1248e83088e1bf44598142837f0fbc0bc8559154e06fc41f87051d1506fe1f78aa7037d085637e88ee837f157c74580db1c9906ee7bf812f003e0a2c1f78179154e157c721412f851610d4097898909ae1c1451b412f886a0a2c4c484d70ab201fc7828f3901b719d41cb40d98d2205d2023c5f70ec1007e06d807b003e1bc429e401f80f6036c2c080b505160fbc0238d1f087e3b9406c8eb9003e13bc6198e2d00923af206cc0db0d3e01ec2c080db051610fc772824905063b9c1c18ee90eca347c02380b501b222cc45c88bf122a221c63d8bf90d8e1b1415282a3087a1114223833f1c5a1f0c00a896d233621ec2a781bb05fa04ba06cc1c71dce1d941248d1f008e1bc410a821704fe09f417c82fb01f23af42c780491c5a005406c81bf225e108420f84d1087a12448cd85f7115d06fe12488c5127e31ec36386c5054a111461140db80f63b7403d80db05161bc41f78ee30e1607cc77240db80f616041458edd02f2157c37883ef1c5a13bc75c855903e63b941248705072e06fc06d85b08abf1bc41238443047222e446285b90c4d13be08984ee8a7b3b8c177c5f905dd10fe37883ef0d2a05d21efc4a70c3a12bc1ef443587de1bc40f940a181421bea214c6b30a790d9e354855e85170a2c1b38ae30852147426b4429886a10fc145842906ce16342a18ae301221bc41f7807f1e7a3ce4719844907ea1a3c79d8b030bfa25022c6cae3089a14740bc84d780fe3cc221ac3670abd10a6145836715c616021b3c6b3051500d637884d70bee10a42798c63006200d41b384348b0301ec03f8eae8aa712c406685568793005c57a428b93ea154c2c0891d051608a41f781c7010a2a9c139851d07de071c0428aa703aa1bc48508e850a86423c22483c907c213e44024383988e13e41c1458185160fbc1fa455f87de157a2a9c3ef0de20a2c2ee446383d6118c32f428385060102145c28b13e9149600a819485171604378891d0aa6423c21f86a70de224742a9872f04520fbc0bc8aa704e607543788e850a864284224828b07932f645cb8c2907921dea23ac52508e9160635690a48aa7006c29244758d0611d400d84b1177e32ca292c68308ea438c65980d90aa5125e2c6875c887f10fc3598496851712dc1458bfc8a0f0a044b444ef804a2eda24bc497213d12fe55381130da10a2e40b82b70d1a0a2c3a244998bf212643788491180a10bc27788dc8933164c44e42ef85de193a078c52101e2199440c88dd0f561ff2078c0f1099d125e21f85f90de2067c59387b10f5611cc3c787fc889b00ac2de443f887e427c5718948804f009c2de443f838e02141df44018492111c2f08c75013d0cb6200808b065910060e99010811702dc04586ad202d022e05b808b0801100e19b865888031ad4801408ba01e100c05b840103a640447f9808b087e045c089817909a610548098fa3201619cc16d82490b1e1f9c56a8e5b0542125c237838f202910fe0bc843e81171cbc20a868b2026022c6c78d8b2016020403e867305b62a9c11a8e5b00923e8a21fd00b1eba04c43394261898609820e9c1d3201e02dc35686b30d6a10fc3458683023621947f9844d200a401c7d084d306d63d6c3f3807d1cb202047628aa709fd113605b86b303a61004226900b087e3fcc05b86b30d5a022c807444d8eae113208cc1190469074e7f98401016e403c08d84030d5a21940e990130d161a0c80590171f462a342698f5d0fce141a0e9c0b70d6a100c7f98401087e046c29b900f03a6400a21fc4012025074e22084150492074c25f4403816e1acc80644018d4e02da1b5c11b0e1e03b430f836b0702302a1b5c70f01da216440e8c5885ff110c4148af311f10b6e03e8ec683bb111c44d416d873a021432b40b7816e05b416d81dd08050b6e807816d1fe60b6c05b82ff0a6e1f847d19015066a05a40539017201a134c24d88f911fa217c3a9869f080e00fc26390131eba46843f482a10c6a396a180c69f15190bfe0b68ff3016e404418784e703fa0cd401482f9201a0d741808e5b0b0a178480941dd866a0c040ee40a7806e029c064840085b700cc05b42758c2a20020b6d00b02da02dc807817909321002101c02f05562c020d2c03704060dac320896e82db40440b681a5016e077619a830f053a43ec0d8c02906ca0f341e783a504f218220d2c16d016e0cd414e90fb171617920b6d00b016e0694807816d05b6404c0d886ed105a19cc01787008363403c32e849518ae403c269901682db40341b6816d010a06c480a41a5816e3fcc80781dd07e215140d2808522aa19748068085202e0bfc26990ed083a20a421e8ccb1cb5069632e900d07e209d421f82ff1676134c87686731052) (ReplayFast.packedGroup 6 0x1f243bf843d08c203142c2841f11f22464743811710be091c5268fce80ef0abc032800b0cfa11a42f7807685db05e400f90908193019400f82af01924272157c01f00ca0a960bc909083c309141da412d8c3a160a032c1e1025a019212dc01b0e8107860f0801f0116007c2cd41e1803e022c041806504b6007c04581bf07e201ec7708aa71d0e110c12380ed0e7a3e0c0f08af30a9e23e42a4858513590196032801f1522022a13fc0830115096e00f808b0106007c03281bf2152427401886a9172508567e782351dc105561f584dc827f0be41c34131a1223b841a18e8680cb007c04581bf042a019404181311f9e09fc84e858f00f63b8400b82010cb2187c349831d06c6179c743802509de03fc3a3868b05421584216813f181e2d92032c01f0116020c03240778d2611a40aa4065842a007c7c1801f011606fc7e780772122019400f81bf07d6022c114807b1dc22a9c74382470efe10f41e9870882ab00540aa4065a1220fac34a83e3213a00c40328ab309da1f242784077803e06fc7e78559054a42742c7871704b610f403d8e871dc2009400780ff154e29fc1a4806f01a201dc4e242a58ab20fcc0df8537003e08a4018807b1dc203c474382470cfe247c3b883870666086617c8518842b100c10a41318262424210ac01f0116020c00f808b054a007c10a8399212108560df801f0116156410a800507da427403d8ee104b60864743425b848e1cf40f0421981fe03e40f682f906c60d8435e827b07d2096c10c42158ab200b403d800d1dc22a9c7438247067a42740f0844304290a960418f8284fb390c0158f8081b31ba406c41bf803e06fc045416b8d4e09f2076c0ed10b207fc30f831302d50a8e275886c85170fc40f9422d845a131c32c87a712b10a0e32385aa84ff0fb41d081f284fb1f2454583f70f69084e37681668423092445c88c506dd075e29d83fc837f007c0ccc07f025f020c79a40f187da31aa067c6b30fc101961f68198806b020c03f845c803f1bc400f80350bf203c402383bf091e12c409780cf1fee01947fa412f806a04bc078c6f1006a17e424883bf010a071c3408c0501e205362fc86f100060214163849107be12b42a381732335040e323842f0a110196378870b00c900d600f803502063fe2097c5f90a42064a023c3bf010a011a00fc60b003e00d480840eb83e642ca023c499038d00d60a68ff3006a0f4402340c1803612141154047829a011c13f8213008f053401a80471e1a03ac80581790abe405c72d80271f46163c060831d025d03ae01a814d2016137c0758179054e157c72d9015004e048c7d190130b1e2b543df82450ec603ea075c6f107de1bd420c82110d7d011e023900d01223c3480b900b054e1bc41f78179089a396c80a8373037d011e37a900d1e1a402c04881790832405c22682a71cb6070480988d30d52071a01ac035029a3fca01ac1d704fa0a0c0a686f107de3b1c01a8003010a0b0c311901514aa1bc453890130492011c28340358de207ac72d80351f46163c2008a71202500d672d8247006a1bc41f790f9054612bc1459015202e03ac37c88b318861bf2151c6f10d0212342f884e90b3a1f2c393428b848e1bc41f78493095e102480a850710150a0e0eb827d006a0534806427d84fa075c0a6827f84fe10d48058f5d20261c142ac80db1f4509fe1f784ef0226396c2af900a84fb075c109c14d0de210a480642118882404c469817483af0534763814d00f23c320dfca9b202506663548544829b14dc0814143888e18a2097c6f107de45548a684e10b920da424784b50b81011e24980470d01040e0678103025e007c0c98451208d040e00f904d0206033c00f8179086a04bc20a83f307de2a9c0ea822904e61bc48278e6b0882092c11c88c5127e02243b4862905420c743b182f70c6e050c82984f9092e176a0a1c44106421ccc8288b990ff20d1a097c01f0b15040e067801f0de210a482440cf80fe007c78e40c38b1e075c1c840658a5a0b0a00fc01f029a064c03285f90a4101de07f85d080cb007c0a6812f0516064c33386770cde1bc40329093003612c465980cf0d96155c157857715ce1344108840d039a10f42ea841d05da23e417c8e890206443c1cd406580ca0fbc03b811309de157c74440778326199c33786f100ee091c22181430472134449f8bfd21661b1c0618b4c80ef0fbc03b8e8921662a9c368847d049901de1f790f9001e3a22032c06500ee005c378909308ea2a0203bc0650de2033c849406580ca047403b88730abd01de1f784ef1d110196378807700ca091c2218fd102861344246849307f623bc2888f8482870bfc7c240659d121bc41f7800f004a01940ba4077832601dc0a18e8883271bc40c9848d092217dc1ba419389ee13a41ba85f0829b053408d812f1291053609783bf1291050e08b855e819f006c2588cb30326123c36580cf0ac504361a384b7015502fe2da80bf021904be00f86f1025e005c0a1828b033204bc0a6858f07de044c2778435037e3a0c2009094837f044c2c7855f1d16149c5624199803e04bc00b83ef029a30cc29b828b082a1bc40cc84b11966145424785f1019a134427b843709d215f42ab8463019e236420680ad087a175413d841d080a23e417c910f04262ab472a4199803e04bc0a6828b002e0fbc619811d126e))))) (q (q (q (ReplayFast.packedGroup 6 0x2be00f884c812b043c3b4406189a2122a011d03b004641ac80788ed20c2403c836809520b202bc13981d500c221947dc40619ce2092c22080ed02a639c40308f7281db03b416c40af87e2046c55388fa812b403c03d825b1da1008e011904880c712c400d806308260252011d04d004640ea044c4b100362da2011c0890236008c47480678b163fca011c2ab0112046c1f780231ffe019c2de807b1da9019e838905d088209cc0ea8e770496100c73b815300f63b542158f7900c301843664023a09e022408d831b06160db43758c170bda17cc06986a507de046c006827300ce02bc16f802281a71bac27484b3091902be3758c170bda046c1f7842b17fa12dc27485970b9607940c28181064e034c14980af03a20bb45a0430b81120c2c7f9811b0b7a162a18dc08902360c6c18f836d8b7a0db44328f9e86db21943b7431f84e60754432806780ce392a18dc08902360c2c2de858b1fea3ff42208ec30eca119a185c27303aa054c0338e6a811327ec04482aa85c70bf418988590ae607fc42842ab9fe601fc78e426389be0a9c3284089804a09cc8279053004a0754735802d00cf046c823824b088e098c0338abd0472231449f80890e6a18a2033c4d104960dcc3b282a10e6e2e5c5cc80670ca9098e42382630eca2af213ec4e90915098e62b86bf0926153c0668568834b161c7f8410b8f06430204cc31b034901be00a84570056230c2ba806f0a5e042c1ee82e3179a0262023c0470062046c62741fd80fa3b5a0ebc0310556058c18f41cb87261da20e0c2e5107104e6131860c826301f477540f7806204c2064c0791d8d031e03c8ed680c3046c272404787ee07f407b8f1d038208a40648091057a03dc023811b0d66168c6288c4f0dca04e40fd802b0bda17cc2a782730cc60c2c42c886d182a10f423c85330396120c05580c7053201842188b6c838303dc08d836d0353245c785417f80fe3fca07bc0c901ee04e61b386a90236168c37281fb0bda0c2c4368c15081903de064804703ae226407b81390122046c2d18b1d189e07ec015854f038104e604882bd0b42054c048811b082a1acc2d18c4f0dca07ec01585ed0a9e0c2c42c886d182a0e6413e84790a6604e40c6807f1cb503de0eb807f2005032607b904b023603dc20c8f41035205fc07b81d71e56046c7a385a3189e07ec015854f019238d20d4c0f70351107e375868e881b1164074404781ee011c0d4c1d3035201fc20641a9808e107c0e9808501ee06a4374807f1e8201ac7a4441f808e03dc1b6840d083301fc0e9440d837e3caa151cb57174e135460c40f787ee03da12cc0210e8108961128b8d044d03de12c80f70545100e4328fc08547046c2d18081054621645728403163a3c142d181fb0a9e046c627802b04b23ce477e8aaf1c6505fe37285a302fe07ea0e0cfd31fae0704726427d9f163e1c13e81c1854e0702151c5a303f6046c372817f8c2a168c04b817f0aca0a8a204c07d01023aba201c0810e610fde6288b7686d7006401e430b8122192204bc6a7012d0abe41682ae85b307fc1b5422d845a14320fec6b303f9029e35b80a6809b1a7c02640638036018a16bc52b0615058e16b8162826f0f5c16c40a3814604da108c66504210fa634d862287bf12c41ef429f8aca10ea077c0ef053d0f4e353846c87831bac29a43a182260f02095c08502550e6608d8c34845b044c11640ed823603b20d2c6b703490e4600d847485b7020c16d436f8c2a1b6a1b4c6a11fe50d0e1f8914a867f12b4330433d8d6613ea0a8c53f02a10ce6042895c8553129c15442fd8226196217dc1130c3d0bb630d85c2808b083402242b9806213f2157c6ad0571098634b880e84b3075c38142118c32285459341d782360db20a2c07d1d9904c62768ace81ef011406dc0811e39017e07f84b8808b007c02f808b0236011454840c5863a0962032cedd154e3a0a02fc0f7003e098406d808b037e01940eb8211018a219c03d8131212210043f4858500be3e0a032c01f04c2036c045806501aa0512152cee321260d0c7444261803e036c0df80c5213a314451040f7803e022c07b87dc81ab1104108912f1176035210ac9fb11d103de43280db818a011400f90a8808b007c04580830089012e462893f0951011607b82af0492011400f891901b611fc2c7804b02a60474042800b000601940df8e87011601ec7709155215e085485684cd087a1c5438442158dd2098207bc01f054a011206dc01f008a0abc48c8065045211fc17680db007609cc124818d0076054c08e8085000e427407b80cf0d6642bc856817b09f61d940cd8a5081b70114176801f08fe24640458153023a01140df801f00f642747438ee108ae304c3a840499dca2a9c7454045803e09fc022821501b601940df80b5003e42ac6eb81551d0e022c03d8ee10092006c510909c842b031406d821503ae007c108912f1252424210ac0db03ae06fc00f808b00f642748488ee1084e20d47c186c31d0d075e06282ae81b7031406d81bf003e0bf410a40db818a0bec00f82af01b63f742208211225e22ec0eb841e81b7007c8488211225e108c29d80da85fb01ec04542fb803e03147e7833921390abe032801f215503263158c750e41019603280c5803e09fa03bd09100d642b2032c065003e28b403b82af0192019400f82290d4e) (ReplayFast.packedGroup 6 0x3f412283a50f7a0bc417c878b042e466c459843d122a1e0c3648f4e83bb00a420a86b5066a2d6c02f82430b5e0afc07e83a505e21e2c871833e8217042c18f81690bfe05a429c41d59c663ce4782858f0bc1042e045810b03aa075e79a808305610756168810b8216017c2ff410b882a075401986b500be075c1e3810b09be126c3c188f9217e42f4746890b03b9075e1f5869b083d022e0458f330116029c798408b8116075c04881ea83af075c045c08b213e097e3c190a683af075c0f5c07f0659075e0eb8037066a097c5ad8a8707961f2419541d7814e0cd40f581d681170b941b6908f13321e44045808300ed0db605382df21390b96378805f05ca423a08fc8f71206047a1b4c2810ba507ae45a807f067e402c0bc81ea867f1604064433b8ee606d2193c7c90f2606445aa431f8d3e0c5a18dc0791dc102fe05f85e30b690c6637781f2862f0fbc35891868617001c1df42d38d120e42168c07f05610ae61cd860f0aa90a8e00d869b11e907961f886b507e9075e01b86b705462a1a060c085196612c4060848e82930c640a441778056419a0b5c04705a613020aec4e316d1040608086bc811b15ec61e403f86160214005803f005e0232068c7f30c49026602085790afe0794069405f8de2101a01fc30b007e045c0eb80990d6e03440b5803f807e0cd45dd403f82ba0c2c042800b005e044c808808300f642a47718c5b0d6a2d6c19a917104821bac431803f05e2095c1b2837d06b2017c13c415d82ee026435b830b05a2045c0eb80d183be316c1728335106e1bcc3da87bb18b60cd45d38359032e172408b811301a22a1c0ef8b1501321adc04280030f92218c31c881f02ba09e462587290f36187415c430780564172168c17702d7026435b830b09e6045c0b5844a856b00ac83a41778f0605da158c6b5016d05de0bb82df216105de18581770f0605e484d41778f060c2c0bb827f0962021411585530d120c2c042802f16b60cd407e824106b21b64158838904f109fe80c807b1dd505de01782b50d622eec27c86ef01ca244c0bb4203810624020f0c37b0702078a0d2cc5b005e069412f8191032d074607f800f00d9069635582028337213c317417b86de025a0aac69303a1033e18b879a805700ac023872f046500ae01581a50ed500ae06781a50e5e08cc1f681550056412c033807d05a23b320aac1a502aa05ec06781a50e5e059c11983ed0062412c06586b31ede39ac8238fb50ab22abc8278545123e41444bb88f7111209fa0bdc0cf034a1cbc11982df2082416401b81e0819f033c0d2815581ae3c72067c72f0466033c3c0808502a9033e397823300620cf435980cb02ce033c18d819b060e05ec1398f6f2076413c7358fb520a20634125857086371cbc0538232834b1cbc0b38233003e0ef40d2872f0466059c37882e587da17aa13fc13f141105ae27988430d6e145c053833518b62e9c4c5806921ba1f240b5408d866a316c35a917116b6218c1788361011a114a119c023209107ae01485bc83c305e438c4185877e1bc42a9814c82bb00dc35b815d05ca31320a2c145010a07aa0b5c843090231220b0c69f139627240c8882082bf2884042919b0ebe272c0ef815e828b115c1ce8adf05521a241b840cd89560332076c4bb15f5036e119816b030a230204fc4951089018e23286a70f9e2a3a011c0230236018c0118067a08e05e48264023a0a605840118063077e412c06d83bf2096134c82383f100ce4144374804103e6153c3b6904e80cf0efc82584d3208e0fc424a88451cd62a9c0a2402380ce3c7406b816100ce3c7426f841508f603b481d8023013e0a9c35387c90bae05ac3d7839e81db0cd435a839f0f9203b2033c96b02c20fc420a847b05da008c04f8aa700cd027e35387c9073e0c7481d8063208e05841f884151cd60c6c22185850b2a078404f4255888608de2a6854b0b0a1d620b0d04d02c208dc23d878304fe415211bd04b05b202bc81d4161a09a0c7c7da896300c6411c73584430e1223fc89d88f922022b842ac8f6f0a9e163c82583ef06260bf418e8161031610147668255157a249411b868e863f258c826904b0f064154019801f20750c6e35381f30f921dc4545839f06660ebc41b86690cce11c2185c02f0e310bbe000833b0cb60392176c02f061d0b7e041832c80c7018c4b542d980521c62157c6f105dd079627485f70e3507463e98a84830b208c2894063882a018c0e8818503ab1a5453886eb007d0746031847b082a012c34a86a7038e059a0d8c7c904ad059e0b3905481c71a9c3e480e280c710540318066830b105423d81850095065600183e9032906160c286b5036202140e3905483631ad428e80ec830b1d6c0b3c783209903b619a87190c6e06c417b40c3895e0cfc0b3404b81da012c830903f003e41a4061878320c5030e7fb811b030226f2025c0ed2096061402580c302f2043c81e40c3830a012c1f78783208a0a5437b8c21084a0e0c7f88fb3063a0abc0618f1a830b02bc02541818dde0f8436986d701d1012e827804b207505fe2b3856882cf103c335404b8096059c00f83ef0dee1ab44658f210bb6311c27a865282cf059c0bf811b07de3c74553858a82ff01fc0b3c3690529012e087817f0dde3c748238e6b09f2110411c86ad0095043e377816681db412c011d03b0046)) (q (ReplayFast.packedGroup 6 0x22e1b181a280ef01dc02e81a702bd01de09a831115a205ac07c808b1f0642ac8078e871f9e092c21c807f213a3cd435983b7063a0bcc8b08077019e042c2bd80f68117039c045801902bd022e02e831101c21a8405180f915a200041148a11044e089416e83d514de0ca41ac82bb16c633dc04588190fda08ec3db86b3093a02ec32580e50ce504d60008a9681cf017435686a10dda0ce4569803c80270c4407086a10026069c0e78a11044e0e2c3e2813d19ee45843e587a304ea160a070c36306620bc2051c005001607e2034c363065e24ea02ec0e7000201a4009805d026a00840ec405d80d2004c5088245007a1a84188822704d62b4400081ad0f7a01740bc90b521664044035909f08821b2449f8941225e01ec8928645083a3b8c11780ff09a20a84070405d862201a40098a1115a2039c00080a3040e01a40098a110d420c441138ad101ce0174098c78304fd028e3508013044e424c808805d012701ec77140698622039c000816b01261bd403480a30262055c0bc915d063a03e4359820f1d0a3e045038fcc82af1acc84f41318126039c010831102d604c4049831104e200047718001035d028e00080e7040e008601081950079024e18886a10452024c00c8a110396089a049c0a30452055c1888ad1000205ac07c820701261e0c7c690a71d1a3f642ac8767155e42f2049c31115a200040b58e89216a427c771876700d6127c04990b2814705ac11481570622028c098c78301f2426c7c68e8d107e3f62051c4150452055c098831101ce00040b58f851d1242d477190930a3623bc07c88611fa2106c85980a304c1055e1888b2b039227fa098c0e70d420a52051c00322ba0c4417a83a300261dc40c1815a80d30fbc636405d87de438c11580a300d20172073c1310002039a098c157048605e401e80190f0604c2121c0010aa108f622090b282af00040ab82078866424a0e7c30317c1072e0d683590395055e0af81cf094a08a40108a1106221a8c0ab89ff035a0d641468611007a045c3c18261066208948b08081074a11bc79f41cf82be0004114802114220c44351815713fe06b41ac828d0c2200f4808811704c20cc41129161074a11bc4a441cb84c208920d1c33105ed039e25290a8819f27fc30b8b2a800309640004093994e072a000c5df000208f45bb820702bd000611e804700023b1c806900b1cb6110c11e811b02d608a48ae8311039e0c745bd83a306ca0f5c1ea837d0702068c0678cf7048a09dc2a786d90462169446280e71176024c1fc4001847a011c4fa8b77000208f408d83f10452090c12b844302be017c8ae86a106220c745bd83a306ca0f5c1ea837d0702068c067824504ee15ac2b285a5048213a4073805901c1095e11e807b1c59090e11e807b1db909063778bf4847b00645bb410180320a1c08081968273065c143813884470b8445741d983b2087e0de8edc83b3017c0ec8179043b06bc771416782ce3f2a0a6c417029901e677580791e7d05362b7866d16d2466c0a6852b09960b2c33787930f9211da0adc7c90d4e056c3378677025e171c267809706be122a0adc387043a0ed206bc6e915a6205c020812d056e035c10f8cf70b9e160c338861502b61d0c1914211804219b2103c003077d04b6103812c841f428c38e90a083d7025c2a641df83e6404a0eec2bd05d1075637781d483af12ac30141d587e245420b5c6a102d5074616e86f107de1a3c14d838b0c2e0ddc30941c985ba0a6c1c583d5047901960328f3082ef4244269909882d70074089820e82d30a1c111416782f23f4207bc1df00621acc19e80f707b5057e10182db201d0556204831b1e6904be33b81548243006c0b540638d2a018a085c01b02bd022e344845280bf017c04540cf8d42033a06bc6e912ad03260fe907a8183008c0bb40a78aa60302012c02503a1017e03f80c8807f19c41084015841a005201bc03f006b00d400a80a7046600dc00a816902cd00de3ad8035802a3c7401a8037002a41340239048806b00540118037209a00d406b4037802a017c0118037060e0e8482b403782f21c6401b823280bf05a4426401580be05a400a8035066a43ec187800109ce046c16c86b5053a011c1ae8b8b06ca074c2cf87b5079a0f3c15986090f1209e433d86d5052e1d7428185230a5202b410140739e6638cc0e48f3880bf005419a90fb09ce046c16c86b5053a01cc12b835500bd01ce00a811b00e60efc09781d281fb21a42aa408b8b023c32039c01500e600d41684073802a106400a84e70d6a0cd408d83bf073e0d5487d82d9053a017e1b283cf074a18243e48278806b0cd487d829d09ce0c5c326878921b900a617d8f84802b00a400a81d680671e0c7a5402985a2005601480151e6d00a645a8015806a00a400a8033078e05e416c87831d1a36bc41f8f8c806b00a400a833502f20bcc17c82d9006600d443b81d4806b00cc373807f02f20b6472d883f1b5e3d72014c01502f200a438c80371e6500a60bc8719006e27a200ac0151e62226400ac64502160054014833502d216bc14a82b100fe17fa00ac10b00e600a40458415002a1ad4019833505b22d6c12185af05860afc15883b3074a2c5c86e82f1093a1b0409085c90f0e1e2c42988010de6130c01a4015802a01cc014841503ba1ad419a8b5b00be090c2d78241057e) (q (ReplayFast.packedGroup 6 0xd2012c0fd023d008604380c880132a9c0078025004201a407b803301ee03fc06e80690012023a07bc3f103620094000810681bb03dc0124069804a00041f881b100d205fc0e04069804a002c343830900d204e205bc13705750156011903e80670fc400483ed0d1603fc3a380dd039605c40a0402580120fb40e4815700aa00cc07f81cb0582043c119804501fe072c1f881b100160a1415d8059004a0f5c16a813b05e900ce1f783f103461a2c05b807f010600cc316405582ae0fbc34580b70332002c17b863705e600240e78163079e00943a380550275055e0f681c907de0fc40058157209a42a4022833701f218dc1b283cf039a29b20abc15707de1a2c0c1415783920fbc82583ef02ad04ee07f800f112a04ec35e41cf8016073417981cf069e0d3401241cf8746003c1f2819706fa22520e6c0ff00120dec0e687fb074e065a0e6c35306a200920e4c3ef0d1602dc04181c8839700241d583ad01b907261f783f1036241ea083c3ef020d07061f8907c837f3dec83c90770e0a41fa0d8c6870d16079c01b41ad806a06b40d7c3250d6a0cd41798aff05e2000c00380850b7e089a0d6c31100690556353871d0d260bec18981c70c85044608d856f15ca458c2308793007e1c42039c11b008e069c0d4800105563ccc08881ad0e7e15bc572869f0b0a01ca088c0471e66044408181a70352046c39f81208223046c088815503320dac0e94111834e06a40d686a7023606bc088821500bd06be0238f328223069c0d481110d2606b600082ab1e62035479c41118206069c0d480010556046c1f8868f0dd61bbc02f8f311e1a052c06a8e33146e014c16483270b8a167c0bd856b07b60dd408841a796b200d2088c48b08d60442081c1030ce63cd2081c1030de200d435a871e8207068c0238f29034e02140d686f10bf20b1c60281c70e360754081854707be3c9c38580bf1e5906b60d184fe834f068c1df84fe834700040df41958786080a0c3c11520f10606801816b80f63b5a067c0190d42285c12980ce82670fc431d401f8002007a05fc3f102e901e601b903a80df01e403790c080f302fc775406f87e605ac0ca81810d3e02fc03781870452000413982a9034604cc03c41a38ef642fc14c876505022dba0cac181217902fe116820b0036288422680be830f09241238eaa83030004077417f8f0642120bec689047104560009049008a429a083c70320f5014e08a85730d2607d41934051820e0414029805107b61df41ca40df822a15a40bf856d01be0f6a074c48f187e123206fc0e9165102b60be80ac811f1a2c1d583b10766023c06f87bb0f960a0a020c3bf010a01020b6d00900f63b6a0a8c5690aca113a087c19502da01140a8825f021e055c1f782950dde0c640d181ad030d043e0878157808a12920a8c19502da05440ab909d02d2427a0abc1a702ae0fbc14a86ef010a060484980eb035b09242dd88a082af069c02290a921220fc408d80d5215618ec3498327029615ac2b28e8702ae0b220d3c10f04b642a20a8c9f9032a05b40d3821f02a20fbc14a86ef063206bc06a81ad00f63b920d7c08501d63b8c37f849f047d06b637783ef01aa077a0a8c045000242a48588ee107e2046c43280d5215618ec2648299215a127c14088a31d0e1a4c19382c90a9e054410d87df17a5069e0d3810f1201069e08780452152250c3ab812115ca3a1c85585850801068e29b81a1808a081a0abc59f02ad0656356800108f6060a0c4c249145d061e0228a2e8307020c05b416d800208a40c1804b20960fbc0b641838002258a0b6c6b92096241412040bf8d3e02fa0b5c00120be08b415a414f802e053c0e6836481570fec20e849309a202ac245412f825e1d42030c17b00c105a608d818082b71a9c3e481eb073e16142cf8595063a0f6c3bb81b5059e03ea0abc3db08d60cea0a5c11b048e110c39e83fd0a9e07ec2c285e7135a0c7447c88e508e5035608d80d4828b085c2f48230828711a4563402d805a18dc17b818903de0d9209ec6a7036104d614982b681a7034c2f683c0825b0fc42b9831303fe052c277886506b61e62060c045000208b410980c08243458c572869f0ade0c9c00082290efe2724230881d0e21042e87d8b7b0f520c345aa879281e70b4c07940f7803200843508287121a04e2079c16d017d039e871808d045502fe25890e3055215ec05f40418082205c37585f901ca15ac506832280df0aa42088adf08ae0514111806e81cb1f2c2b2879280bb1a9c02e40a381460d02070c3e70285035e56382450db9034628f8e848147167c09040138d42004a04fc6a106861bb440b80410522068439285650e86128419140138dd2205c00980f305220704392407789a6027a02ec34b036100861338b8e80271ba45c8400182d6000402e8013062201dc010818680ef0c4440b8cf70082202434e838f06c60d8403b812d056e0a3c30887d501ae284203bcb2b06b20d12009c05d00ee00040b5822901c2004a035d0b500d6424a009c6f107de450c18886a10146004c0728225000600648ae82f50f4e034467b40e586221a8453783290f9a2d8c67b8a930b8a1fb43db40e186221a841e889ff03a22caa067c01902d101de03b805d000202ee0b580a386221a5c0f1820505ce1a9c05180e1103608ec3f8860714de1b3c0cb82651655) (ReplayFast.packedGroup 6 0x2ccc21e824501a1049634c82eb10a207ea07fc01305f60c4c17e857301bb0e8c07f40d981b200d618784e7062200d206cc04720f10106122826880271ba41f880dd0d3a00048b880d9008241ec00981fc8243011c008907881bb0374305896a81bb0794022812100820372090c60b0659047e0b4802e8237020485540d38be6034a083c047211d02860048e84810701b4064402f87e2046c000811f010641ec807802f020d020e041811b023e00041f89003005e02840af411f8ce6046c00081a720f5046e08d81990659046e026804705da046c087907682370bb4196815f0012020c023907b213a412c0a58e868233011c83d804b21220354855411782f603b202cc24908821c4c19088f9127e108c45d858500b20ff208ac8b9118a0512089c6a706521f4406740d78f9203b407b817b019e161407e831d087a035a088c249225231ea04ec09d0752262c0cf410b80121c0a02cc54f03f5000e00180588213000c12a402580060092083c0030329040e001815a8203000c0a840ff8006053a016c003005903f6001823680cb000c03240f7800607aa07ac003023d03ce001814881e3000c1e440ed80060c9a073c0030f090396001877081c3000c15240498006012206fc00301e1009e0018026819f000c1cf40c380061132060c003046902de00185bc8163000c2b440ab800618da054c00316c1029e00183ba8147000c59440a180060f0a004c00300110036001800c813f000c17b409b80060bca04cc0030aca1e642e48548812f1a7c0794093808e1d9a009c09f002501be048806e811f068c5e5408d801e075a045c01b01d902260e1804703b500f6001803c810b000c510406d80060daa035c04d20ed019e00080450045018e1518160801703843f4400380c6000c80180dd0006400c033800b00f63b5c05386f102fd019e0058179000641da031c11b00bf00dc18881ae8017046c0018007a0fa00dc808807b1dc602a40d640038236002c8088a91010a0a5408d800b0006404400380450126082c4a481130236021411590e308a2039c240857b08ee13a45c08bc7012d002e005800700af0114098400b800e01140018113022e02143c18ac320323f6404190b10456438c105843d022a01fc3848f3f11f2023442f84a31d19001e000811302360214005802b209a414c8aa884c8007000408d80670236011410381792022024c036854f00be046c022820702f2045c0b38113010a02240038003087a0d2453f81e9048a21f43cc40078a9e3e1400082291d12091c0c6862705f20494102879b0f3209cc1c681e91455000e044805f023601141038179202208a4042800709260fec04188ef215243b414a80630006150484f40078236015c03540038226045c00380030a16093488581f1016d022602f81130236011410381791f0a404408b8167000622cc45c90ed10c222ec04190a900c6427c46d8e8901fe02ac042829502f2044c08b811b087a1104044406d80be044c08d8045040e05e47c29011022e059c042806d116622e443088bb00f60ff40418ee3087a42a414a8063213e236c2208e89011342cc353871d025d01b6022811b040e05e480880930112017c089811b008a081c0bc8f852022045c0b3806d092601ac1c680571d121364313826f2165015e089838d010a002c25f80570c4209ec0b2406d808a081c0bc800700060ffc04188ef11ee42a445f888900c604a484f818b031a3a2407f806d0692091421e823102b24812044c05f0226046c022820702f23e14808811702ce08a40428003036e06e4771806b09260ffc04188ef2152218414a8063096a427c46d8e89112a09ec3ed808909d203d41e990b28113045c003850b049a442c0f88b3e80d7000c058898304f62ab4744405f808a017a031cc0700d5017e08d820702f2191202cc08b0ee204d201ac02f0069013608d89fb0e320164061804c80b301342b781fb0d3e046c047830d00c61f5c5aa8679164e042c1f587930f4a1a3c3a082150dde122402c82ef00bd0136044856f164e07ec31f875700c61f5c023804d0c0211545b8408f8ade07ec34f87990f5211ca044c75b023608443ab869f0efe1f2408840638eb6023c031809920f602240b64099811e018c041900880c7023c3ab809900c60204081409980c60abc83d869f0ade27ec02383eb006a45c425e894b02de0a7c51240638132026c2b7869f0036466c5b4852b0232061420b89fb0602011c1f591550152018c23b80a101ca088440d8799062a0402031c56f0d3e006c8cd8b690a56018c05140a1879e0f34295847704ee199c0a38501014102a662d80ce813715bc34f80990036466c5b4852b030a011c1f5832d01ba45c40d2829f08ed02662b7869f13f6011c0a6800322c6152416685f5013605cc054809881371a7c023814d0006458c2fa81850ade0b3420b89fb0816026c16280998cf21bea047c047018208a402381870eae023c34f856f1392048405f819100060572047c0010ade046c0fd85851d1a42f4200905480e3150c10b40118226023c04c907d04020a24045819701ee10f422184411cf241fc0088531010641ec06f830b021201c207bc2370bf20376041907a813314dc17d82fd038a0ab47e280790b1e01fc04181a920f602641f78155210213bc83f83c51cf1023e84280698f060b8c83e40338b66)))) (q (q (ReplayFast.packedGroup 6 0x38c7ec4021801e083401b8003008a0054252401f801e0fcc1068037000601143c18fd91f1a03942ac807d1dd6007c0408f3f00123a34557883f217a00cc33f803106660864049401f801e083401b8003008a09141248247217a3a34563843d08be20540194015841a0b7a008c783038a3f62001c0150302004425b801f0f06000c84240118022420200fc00f20f90046008801595b241ea008c00f002241dc83e820d006a05fa008c00f003e3b5c83e820d07e61bd43c1908515b241ec1f786f10042400c0f98033002a00440dd81bf1f89008610683670049007e0438021001e41f40bf801f030100960078091004a00dc00f80df0c6209cc33b877b210241dc841907f1cf21d94224824f172e17342e38bad0a762ec2012c00f006e007c83e4015801e00dc00f907d001e007c01b8033200600d401f84352102420c83f80110eca11040df836900fe3f1476b8015066e00940c9859d025500fe0078035006e007c83b402587de1bc434786b30066003c01a801f006e420483b908320fe11040be893f004a2b6c5814035801e00dc00f900307a2007c0b540338066003c01a803720f100d603689f88067003c114909f0f06061a017c31d090e2932016c00f00bd008e17e831301ba0bea009c00f045a3e12007c0470026043c0074013809a004c01a8047005e41e2009c11f001f00b400790fb08e6004c35580328027008c024801300ce41ec007847306220b7a011c60b0027003c87d813d0059003e02a8053005a1a9c024804b0046003c022804d063a004c02890990d2602840aa87c901da15ac2b2807302f600fc13e40518092012c0118055001e0114029804d005a1a9c02480130d2605543e480ed01ae00fc030400f806a0ca402a8053005a1a9c024804d005e004c0258059001202dc00780270c16421435c806912c202a43e480ed0ad6159401f83db00a211ac056807480b30124305908520ee00b435c80131cf204244b08069022d0156026803500b2015483d804900264204841907700ee39e202cc03500aa41ec024804d021600ba02ac04b005a01240118013008a1bcc14540538be6028a025c03500960004041402f8026420483b802f1dad012e01686970d4e0cc40e3831116f607841b24049806a0122019c033060602f2024c04720f200040c387d7005a004c1f886a710ca044c7e6869303e6014c3e480f701da3e0406785850b3e17142b5831d06620f6c0248ac7066614c413681e101cd01260238001209210f42358e85048e147a01fc1f7151d00b6026802d0026011c5ec90a3214a4284847803f00e600d415e818720f214143eb800100920aac63d8123022202e446084db05f209ec5f38753213a2dec046873b01621dec3ec81ab183500fe0168047211e004c5ec803f1dbe0024024803520f1012602390a11d0a11240008629012a41244a0831d223e11cc17c8070807f00b4023908f2142004c8518bd9010e127c01a9079000241245f3825c805b013401f8023005a000401a9076807f00fc0168035002601ac124804d212e42643b2805b00e604b47bf88651f96092400990970eca016c039800b1d06002410f403f805a013484a402d805a00fc79c807f202500fe016803f006a41fc000802307e2052c024402d807e012c0168ee900b200d476b402d80aa01b4011860b01ea00d443480d5200604847bd802d1f8a00943f48e7880b3000402c802280ab012c036802301aa00d483d81b32105005600a81a8809700fc009804b000200d40368ed88097004c85d8023006a03540099080807f00d40178013210200bc00980010046035485d402f80fa00fc017857300f60fcc025900f0bf216640bd404b807e00bc24f854f07fe23bc876807b010e403c2cc90170b32067c2c286930ad6159400980a500e613a424580a705ae1f24547403f80fa01ec023803f0452000480980d5009500fe03d8035200500be24f802f07f623bc8768ca903f500be0178441164e01ec00983f120261a4c07687ef03e500be220807b1392404a016cb1d066e169c0164013806a004c0178025a0060604004891680270e14026802f00ba004c0238035210a41dc73c844301fa21940348fc51ef600fc02a802520fe1a9c07b87c90b0a033c18e819a807f1a64188806d0132031c06480d300e500be01f802f009a06f435c805d000208a402380d500fa012a017c03f0d720004114805d008e0134017804b023203543758edd20160d1c2f9810100fe0334039402f809a00fc02e800107e211ec017802301aa09240bb8115010244bc5de8064807f017400083f1007e413c026909502963a2c37b80bf1dca012400780ff00e6027408d40bf80f6404a01fc13300ba004c07b8103007e15ac4e440ab89be036a050c4df054e036a04ec0470dd612dc5fe80e90a52043202ec04713f20274198809d079e011c009847321f60284850813300b9028602380d901fe3e04806847305f20004824804d020e21947e6807f05720284039409d80260274055836521f5027606c8001008e4124114831d013a2dec53780e705f20a4c4688e85001204141dc88cd21420914099877903b9027618e804701b2013408382eb024a153c04e90a10e423a1400489e900e5027634c8099008e03fc7c080130266027405f88651516078c089859f0e0e3f340ce81e10b0a28540da80fb032e) (ReplayFast.packedGroup 5 0x3c00a80091e6e083401b80110006011434f800b2166022c03187c90d4e03bc4578033031e0c7408790b70d5e02aa005c00f0022083401b80030d3e00540048f3700163a243c08033021e094485b852504561abc85a843d0f39002e007820d006e000c00a80091e6e004401d800b1fa2032c0198263021e42da005c00f041a00dc00d822d07d6054c128800d012e00e2004c00f041a00dc00180150022004c00d83f3010e002406080e1010a3f44019810f216e007c859841b0fce002c433873507b1007e007820d006e000c12380450f921dfc353843d005e033a00ac00f0022083401b8003008a007c00a8245048e1e0c0a18e8c802b1e0c007820d006e000c00a80330022007c02286a7021e0094860858f04d23cfc3e48009019e03143bf401f801e0054019820d006e000c022801f00421e0c0118fd90b1e09a408790c08047003c10680370006011400a801f0f0642f405a80f9021e0be4860808f02210086007820d006e000c0228188803f1e0c007801f002a00cc008820d006e000c0228f3f217a00240608e8d08723f6200fc00f041a00dc0018011045a008a00ac00f0022006c042820d006e000c02285ff001e083401b800300220114040878300de42c2008c00f003e005410680370006011401483c7001e005401080110ab2083401b8003008a032c07c80270066043c17c80e306f20e5c7454011801e007c00a820d006e000c0228011001e005410680370006008e0228588803f003c00f8153002a083401b8003008a1e0c7c680e505fa008c010801705f60cc42bc80f1007e0d9200fc00f041a00dc0018045003e081a014c00f041a00dc0d08002803f003c00a820d006e000c0228783003e00cc087883f102a163c38290c11d1a10f485e8009158e010479f401f801e083401b8003008a005408e8153003e1e0c85883ef01ca1acc06180911d1a1b0c85e87c90bba033c199831d08b604fc46840158052003c00a90a88053003c8498ddf041a00dc00180890052054c0658027038a03e40198e891f0a0be410482ff06f2110c05988f90a1e15742ad85908053003c10680370006011484980e51fa200c419880351f0a00a400b80f100460d942bc803f81e60df41bf804f22b500d6007909300620c741068037000603941f780351d1200240618f370066043c85b86af09be1e3406d823c806b003c08e9093041a00dc001803b140e234485980eb05f21a4c3e4838700860cca018c00f041a00dc00180450136027c17e82f91f0a00c474482b92166166409e4031801e026c17c820d006e000c02280090186043c85b813d0d5e04448594025801e083401b8003008a)) (q (ReplayFast.packedGroup 2 0x140038003003a1e0c182905502ea1f2417d831306ad002600780070006002400e801700f23b3403e80af2095002600280070006002400082ab0056414c356878320aa1f8c093810e8013003c0018079003200b40c04007801e000c8268001000d000e007800b041a00dc001800900ad002e007821d0013) (q (ReplayFast.packedGroup 1 0x160008003010a0aaa000c00b000e1e0c0028001005a4214007800501760022002c0090d72000c00383050f060014015905507c6414a005c0090d72) (ReplayFast.packedGroup 0 0x3c0028003000201e40878232800b0014000c0010079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34750 : (runProg 6 (evenMask 217) (s34750,get4 s34750 0) p34750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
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
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h77 h85 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34750 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3154 u121 121),(R Z7410 u77 77),(R u65 Z19 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4828,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5557,Z1749,Z1749⟩,⟨(R Z2345 u77 77),Z6552,(R Z2345 u77 77),(R Z2345 u77 77)⟩⟩,⟨⟨(R u5 (R u1 Z207 1) 5),Z3413,(R (R Z7573 u21 21) u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1114,Z5055,Z1114,Z1114⟩,⟨(R (R Z1892 u33 33) u53 53),Z5779,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z6814,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z382,Z3649,Z382,Z382⟩,⟨(R Z1333 u58 58),Z5186,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2024,Z6016,Z2024,Z2024⟩,⟨(R (R Z2756 u50 50) u53 53),Z7052,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨(R u96 Z1549 96),Z5342,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u122 Z2182 122),Z6280,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z2892,(R (R Z7229 u21 21) u85 85),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3208,(R Z7447 u77 77),(R u65 Z71 65)⟩,⟨(R Z931 u81 81),Z4900,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5586,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),Z6660,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z289,Z3452,(R (R Z7654 u21 21) u85 85),Z289⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨Z1946,Z5815,Z1946,Z1946⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6859,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨Z1377,Z5229,Z1377,Z1377⟩,⟨(R u48 Z2050 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2780,Z7088,Z2780,Z2780⟩⟩,⟨⟨Z617,Z4292,Z617,Z617⟩,⟨(R u32 Z1582 32),Z5390,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2228,(R (R Z6353 u21 21) u85 85),Z2228,Z2228⟩,⟨(R u123 Z3031 123),(R Z7294 u77 77),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨Z160,(R u48 (R u32 Z3284 32) 48),Z7493,Z160⟩,⟨(R Z986 u81 81),Z4929,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z5707,Z1821,Z1821⟩,⟨(R u112 Z2429 112),Z6751,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u5 Z314 5),Z3501,(R (R Z7684 u21 21) u85 85),(R u5 Z314 5)⟩,⟨Z1199,Z5116,Z1199,Z1199⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨Z2648,Z6926,Z2648,Z2648⟩⟩,⟨⟨Z500,Z3800,Z500,Z500⟩,⟨(R u32 Z1425 32),Z5264,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2113,Z6132,Z2113,Z2113⟩,⟨Z2815,Z7129,Z2815,Z2815⟩⟩,⟨⟨Z680,Z4632,Z680,Z680⟩,⟨(R u32 Z1633 32),Z5416,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2260 48),Z6428,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7316,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z182,Z3352,Z7531,Z182⟩,⟨Z1025,Z4994,Z1025,Z1025⟩,⟨Z1856,Z5745,Z1856,Z1856⟩,⟨(R u48 Z2469 48),(R Z6785 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z349 u69 69),Z3615,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1242 96),Z5150,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1997,Z5954,Z1997,Z1997⟩,⟨Z2678,(R (R Z6974 u21 21) u85 85),Z2678,Z2678⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3858,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5303,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2162 u58 58),Z6212,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2839,(R Z7193 u77 77),Z2839,Z2839⟩⟩,⟨⟨Z740,Z4757,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5499,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2310,(R (R Z6468 u21 21) u85 85),Z2310,Z2310⟩,⟨(R u57 Z3112 57),Z7362,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3166,(R Z7422 u77 77),(R u65 Z27 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4854,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1757,Z5562,Z1757,Z1757⟩,⟨(R u48 Z2352 48),Z6576,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u5 Z249 5),Z3420,Z7608,(R u5 Z249 5)⟩,⟨Z1134,Z5059,Z1134,Z1134⟩,⟨Z1911,Z5787,Z1911,Z1911⟩,⟨(R u113 Z2511 113),(R (R Z6822 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z398,Z3665,Z398,Z398⟩,⟨(R u89 Z1338 89),Z5196,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2028,Z6036,Z2028,Z2028⟩,⟨Z2763,Z7067,Z2763,Z2763⟩⟩,⟨⟨Z564,Z3885,Z564,Z564⟩,⟨(R u96 Z1559 96),Z5362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2193,(R Z6300 u77 77),Z2193,Z2193⟩,⟨(R u122 Z2987 122),(R (R Z7233 u21 21) u85 85),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3235,(R Z7455 u77 77),(R u65 Z117 65)⟩,⟨Z936,Z4904,Z936,Z936⟩,⟨Z1799,Z5648,Z1799,Z1799⟩,⟨Z2401,Z6686,Z2401,Z2401⟩⟩,⟨⟨(R Z294 u69 69),Z3458,(R (R Z7660 u21 21) u85 85),(R Z294 u69 69)⟩,⟨(R Z1172 u21 21),Z5080,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1953,Z5832,Z1953,Z1953⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3724,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5242,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u112 Z2065 112),Z6084,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2784,Z7098,Z2784,Z2784⟩⟩,⟨⟨(R u5 Z626 5),Z4416,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1602 96),Z5396,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u123 Z2232 123),Z6368,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3035 123),(R Z7300 u77 77),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u112 (R u96 Z3310 96) 112),(R (R Z7503 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z993,Z4936,Z993,Z993⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨(R u112 Z2433 112),(R Z6764 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z325 u3 3),Z3510,Z7743,(R Z325 u3 3)⟩,⟨(R u32 Z1210 32),Z5132,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1973,Z5865,Z1973,Z1973⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6939 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,⟨(R u32 Z1432 32),Z5271,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2133 u121 121),Z6152,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z2821,Z7147,Z2821,Z2821⟩⟩,⟨⟨Z695,Z4720,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2274 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7325,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨Z186,Z3359,Z7538,Z186⟩,⟨Z1030,Z5001,Z1030,Z1030⟩,⟨Z1860,Z5749,Z1860,Z1860⟩,⟨(R u112 Z2474 112),(R Z6792 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z354,Z3619,Z354,Z354⟩,⟨Z1250,Z5164,Z1250,Z1250⟩,⟨Z2007,Z5964,Z2007,Z2007⟩,⟨(R u113 Z2712 113),(R (R Z6978 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z542,Z3862,Z542,Z542⟩,⟨(R u32 Z1521 32),Z5309,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2167,Z6238,Z2167,Z2167⟩,⟨Z2862,(R Z7197 u77 77),Z2862,Z2862⟩⟩,⟨⟨Z745,Z4763,Z745,Z745⟩,⟨(R u96 Z1658 96),Z5508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2314,(R (R Z6473 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3121,Z7370,Z3121,Z3121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3181 u58 58),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u65 Z63 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z4865,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1762,Z5566,Z1762,Z1762⟩,⟨(R u48 Z2363 48),Z6600,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z263,Z3427,(R (R Z7644 u21 21) u85 85),Z263⟩,⟨Z1140,Z5063,Z1140,Z1140⟩,⟨(R Z1923 u69 69),Z5798,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2549 113),Z6841,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5202,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2035 48),(R Z6044 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2770,(R Z7073 u77 77),Z2770,Z2770⟩⟩,⟨⟨Z590,Z4056,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5370,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2212 u59 59),(R (R (R Z6304 u21 21) u77 77) u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u122 Z2992 122),Z7250,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u123 Z3250 123),(R Z7463 u77 77),(R u65 Z127 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4911,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z5666,Z1809,Z1809⟩,⟨(R u48 Z2405 48),Z6735,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3488,(R (R Z7666 u21 21) u85 85),(R Z298 u69 69)⟩,⟨Z1191,Z5097,Z1191,Z1191⟩,⟨Z1957,Z5836,Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z6893,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z3760,Z488,Z488⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5251,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2073 112),Z6108,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2795,(R (R Z7108 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u5 Z633 5),Z4560,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1606 96),Z5404,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨(R u123 Z3045 123),(R Z7306 u77 77),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨Z173,Z3328,(R (R Z7507 u21 21) u85 85),Z173⟩,⟨Z1015,Z4948,Z1015,Z1015⟩,⟨Z1845,Z5724,Z1845,Z1845⟩,⟨(R u112 Z2437 112),Z6771,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z334,Z3533,Z7797,Z334⟩,⟨(R u32 Z1219 32),Z5140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨Z2670,Z6951,Z2670,Z2670⟩⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,⟨(R u96 Z1450 96),Z5285,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2138,(R Z6176 u77 77),Z2138,Z2138⟩,⟨Z2831,(R Z7173 u77 77),Z2831,Z2831⟩⟩,⟨⟨(R Z720 u77 77),Z4737,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1646 96),Z5473,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2281 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u123 Z3087 123),(R (R Z7336 u21 21) u85 85),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨Z190,Z3385,Z7553,Z190⟩,⟨Z1037,Z5019,Z1037,Z1037⟩,⟨Z1866,Z5760,Z1866,Z1866⟩,⟨(R u112 Z2478 112),Z6798,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z360,Z3635,Z360,Z360⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5172,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2015,(R (R Z5981 u21 21) u85 85),Z2015,Z2015⟩,⟨(R u113 Z2724 113),Z7002,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨(R u32 Z1531 32),Z5326,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2171,(R (R Z6246 u21 21) u85 85),Z2171,Z2171⟩,⟨Z2867,Z7205,Z2867,Z2867⟩⟩,⟨⟨Z770,Z4774,Z770,Z770⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R (R Z6478 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3140,(R Z7398 u77 77),Z3140,Z3140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u122 Z3190 122),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u65 Z67 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4876,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5581,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2377 112),Z6628,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z285,Z3434,(R (R Z7648 u21 21) u85 85),Z285⟩,⟨(R Z1144 u85 85),Z5067,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1934,Z5811,Z1934,Z1934⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6848,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z3704,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 Z1352 122),Z5220,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2044 48),Z6052,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2776,(R Z7078 u77 77),Z2776,Z2776⟩⟩,⟨⟨Z606,Z4148,Z606,Z606⟩,⟨(R u32 Z1578 32),Z5381,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u123 Z2223 123),(R Z6326 u77 77),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7266,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z139,Z3264,(R Z7478 u77 77),Z139⟩,⟨Z970,Z4921,Z970,Z970⟩,⟨Z1815,Z5692,Z1815,Z1815⟩,⟨(R u48 Z2409 48),Z6744,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u5 Z304 5),Z3495,(R (R Z7672 u21 21) u85 85),(R u5 Z304 5)⟩,⟨(R Z1195 u85 85),Z5107,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨Z2628,(R (R Z6905 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z495,Z3764,Z495,Z495⟩,⟨(R u123 Z1404 123),Z5260,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2084,(R (R Z6121 u21 21) u85 85),Z2084,Z2084⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7112 u21 21) u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z676,Z4576,Z676,Z676⟩,⟨(R u32 Z1628 32),Z5412,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2253 48),Z6410,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7312,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z177,Z3337,Z7523,Z177⟩,⟨Z1019,Z4971,Z1019,Z1019⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R u48 Z2460 48),(R Z6780 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z345,Z3566,Z7807,Z345⟩,⟨(R u96 Z1235 96),Z5144,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,Z5887,Z1992,Z1992⟩,⟨Z2674,Z6966,Z2674,Z2674⟩⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2145,(R (R Z6186 u21 21) u85 85),Z2145,Z2145⟩,⟨Z2835,(R Z7188 u77 77),Z2835,Z2835⟩⟩,⟨⟨Z736,Z4744,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5484,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2295,(R (R Z6464 u21 21) u85 85),Z2295,Z2295⟩,⟨(R u57 Z3106 57),(R (R Z7342 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3395,(R (R Z7569 u21 21) u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1041,Z5036,Z1041,Z1041⟩,⟨Z1870,Z5770,Z1870,Z1870⟩,⟨(R u112 Z2482 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z377,Z3642,Z377,Z377⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨Z2019,Z5996,Z2019,Z2019⟩,⟨Z2749,Z7039,Z2749,Z2749⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨(R u32 Z1535 32),Z5333,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u122 Z2178 122),Z6270,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z2879,Z7211,Z2879,Z2879⟩⟩,⟨⟨Z775,Z4803,Z775,Z775⟩,⟨(R (R Z1734 u2 2) u33 33),Z5547,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2338,Z6534,Z2338,Z2338⟩,⟨Z3147,(R Z7404 u77 77),Z3147,Z3147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3156 u121 121),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4842,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,Z5559,Z1750,Z1750⟩,⟨(R u48 Z2349 48),Z6556,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u5 (R u1 Z212 1) 5),Z3415,(R (R Z7574 u21 21) u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨(R Z1119 u21 21),Z5056,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1899,Z5784,Z1899,Z1899⟩,⟨(R u113 Z2506 113),(R (R Z6819 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z383,Z3651,Z383,Z383⟩,⟨(R u89 Z1335 89),Z5189,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2025,Z6026,Z2025,Z2025⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7053 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z561,Z3881,Z561,Z561⟩,⟨(R u96 Z1556 96),Z5351,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2184,Z6290,Z2184,Z2184⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7230 u21 21) u85 85),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩⟩,⟨⟨⟨Z87,Z3211,(R Z7448 u77 77),Z87⟩,⟨(R Z932 u81 81),Z4901,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,Z5597,Z1796,Z1796⟩,⟨(R u112 Z2388 112),Z6670,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z290,Z3454,(R (R Z7655 u21 21) u85 85),Z290⟩,⟨Z1155,Z5072,Z1155,Z1155⟩,⟨Z1948,Z5816,Z1948,Z1948⟩,⟨(R u113 Z2558 113),Z6862,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3715,Z475,Z475⟩,⟨(R (R Z1383 u25 25) u59 59),Z5230,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u112 Z2058 112),Z6062,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2781,Z7094,Z2781,Z2781⟩⟩,⟨⟨(R u5 Z620 5),Z4308,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1599 96),Z5391,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u123 Z2229 123),(R (R Z6354 u21 21) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3032 123),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨Z161,(R u112 (R u96 Z3300 96) 112),Z7497,Z161⟩,⟨(R Z988 u81 81),Z4930,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,Z5709,Z1822,Z1822⟩,⟨(R u112 Z2430 112),(R (R Z6752 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u5 Z315 5),Z3503,Z7733,(R u5 Z315 5)⟩,⟨(R Z1200 u85 85),Z5122,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1969,Z5862,Z1969,Z1969⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6932 u77 77),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,⟨(R u32 Z1426 32),Z5265,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨Z2818,Z7130,Z2818,Z2818⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨(R u32 Z1636 32),Z5417,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2261 48),Z6432,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7319,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z183,Z3353,Z7532,Z183⟩,⟨Z1027,Z4995,Z1027,Z1027⟩,⟨Z1857,Z5746,Z1857,Z1857⟩,⟨(R u48 Z2471 48),(R Z6786 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3616,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1244 96),Z5152,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2001,Z5956,Z2001,Z2001⟩,⟨Z2679,(R (R Z6975 u21 21) u85 85),Z2679,Z2679⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3859,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5304,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2164,Z6216,Z2164,Z2164⟩,⟨Z2840,(R Z7194 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z741,Z4758,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5501,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2311,(R (R Z6469 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3115,Z7363,Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3167,(R (R (R Z7424 u21 21) u77 77) u85 85),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4861,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1759,Z5563,Z1759,Z1759⟩,⟨(R u48 Z2360 48),Z6580,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u5 Z257 5),Z3422,Z7611,(R u5 Z257 5)⟩,⟨Z1137,Z5060,Z1137,Z1137⟩,⟨(R Z1919 u69 69),Z5788,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2513 113),(R (R Z6823 u21 21) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z403,Z3672,Z403,Z403⟩,⟨(R u89 Z1339 89),Z5197,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2029,Z6038,Z2029,Z2029⟩,⟨Z2764,(R Z7069 u77 77),Z2764,Z2764⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u96 Z1560 96),Z5363,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2200,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2200,Z2200⟩,⟨(R u122 Z2988 122),(R (R Z7234 u21 21) u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3236 u59 59),(R Z7456 u77 77),(R u65 Z118 65)⟩,⟨Z941,Z4905,Z941,Z941⟩,⟨Z1800,Z5649,Z1800,Z1800⟩,⟨(R u48 Z2402 48),Z6700,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3460,(R (R Z7661 u21 21) u85 85),(R Z295 u69 69)⟩,⟨Z1180,Z5083,Z1180,Z1180⟩,⟨Z1954,Z5833,Z1954,Z1954⟩,⟨(R u113 Z2605 113),Z6873,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z482 u9 9),Z3756,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u123 Z1395 123),Z5247,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2067 112),Z6088,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2785,Z7099,Z2785,Z2785⟩⟩,⟨⟨(R u5 Z627 5),Z4492,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1603 96),Z5397,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2233,Z6372,Z2233,Z2233⟩,⟨(R u123 Z3042 123),(R Z7301 u77 77),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3318,(R (R Z7504 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z999,Z4940,Z999,Z999⟩,⟨Z1839,Z5720,Z1839,Z1839⟩,⟨(R u112 Z2434 112),Z6765,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z331,Z3512,Z7748,Z331⟩,⟨(R u32 Z1215 32),Z5133,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,Z5868,Z1974,Z1974⟩,⟨Z2659,(R Z6940 u77 77),Z2659,Z2659⟩⟩,⟨⟨Z508,Z3820,Z508,Z508⟩,⟨(R u96 Z1440 96),Z5272,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2134 u121 121),Z6156,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z2822,Z7151,Z2822,Z2822⟩⟩,⟨⟨Z697,Z4732,Z697,Z697⟩,⟨(R u96 Z1643 96),Z5460,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2275 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z7333 u21 21) u85 85),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨Z187,Z3361,Z7539,Z187⟩,⟨Z1031,Z5002,Z1031,Z1031⟩,⟨Z1863,Z5752,Z1863,Z1863⟩,⟨(R u112 Z2475 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z356,Z3620,Z356,Z356⟩,⟨(R u89 Z1281 89),Z5166,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2009,Z5966,Z2009,Z2009⟩,⟨(R u113 Z2713 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z543,Z3863,Z543,Z543⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u122 Z2168 122),Z6242,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2864,(R Z7201 u77 77),Z2864,Z2864⟩⟩,⟨⟨Z748,Z4767,Z748,Z748⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5511,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2315,(R (R Z6474 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3133,Z7372,Z3133,Z3133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3182,(R (R (R Z7428 u21 21) u77 77) u85 85),(R u65 Z64 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4866,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u48 Z2364 48),Z6604,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z267,Z3428,(R (R Z7645 u21 21) u85 85),Z267⟩,⟨Z1141,Z5064,Z1141,Z1141⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6842,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3697,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5203,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u48 Z2038 48),Z6046,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2773,(R Z7074 u77 77),Z2773,Z2773⟩⟩,⟨⟨Z591,Z4084,Z591,Z591⟩,⟨(R u32 Z1574 32),Z5374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2217,(R Z6310 u77 77),Z2217,Z2217⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7257,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3252,(R Z7468 u77 77),(R u65 Z128 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4913,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z5671,Z1812,Z1812⟩,⟨(R u48 Z2406 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z299,Z3489,(R (R Z7667 u21 21) u85 85),Z299⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨Z1958,Z5837,Z1958,Z1958⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6895,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z489,Z3761,Z489,Z489⟩,⟨(R u89 Z1400 89),Z5253,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2074 112),(R Z6110 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2796,(R (R Z7109 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z634,Z4564,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5406,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2243 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7307,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z174,Z3331,(R (R Z7508 u21 21) u85 85),Z174⟩,⟨Z1016,Z4950,Z1016,Z1016⟩,⟨Z1846,Z5727,Z1846,Z1846⟩,⟨(R u48 Z2456 48),Z6772,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z335,Z3534,Z7798,Z335⟩,⟨(R u32 Z1221 32),Z5141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,Z5872,Z1989,Z1989⟩,⟨Z2671,Z6953,Z2671,Z2671⟩⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5287,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2140,Z6182,Z2140,Z2140⟩,⟨Z2832,Z7174,Z2832,Z2832⟩⟩,⟨⟨(R Z721 u77 77),Z4739,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1647 96),Z5476,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2285 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u122 Z3092 122),(R (R Z7337 u21 21) u85 85),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨Z191,Z3392,Z7556,Z191⟩,⟨Z1038,Z5020,Z1038,Z1038⟩,⟨Z1867,Z5764,Z1867,Z1867⟩,⟨(R u112 Z2479 112),Z6800,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z366,Z3637,Z366,Z366⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5173,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2016,(R (R Z5982 u21 21) u85 85),Z2016,Z2016⟩,⟨(R Z2731 u85 85),Z7004,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z547,Z3873,Z547,Z547⟩,⟨(R u32 Z1532 32),Z5330,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u122 Z2172 122),(R (R Z6248 u21 21) u85 85),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2872,Z7207,Z2872,Z2872⟩⟩,⟨⟨(R Z771 u77 77),Z4777,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2332,(R (R Z6480 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3141,(R (R (R Z7399 u21 21) u77 77) u85 85),Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u122 Z3191 122),(R Z7444 u77 77),(R u65 Z68 65)⟩,⟨Z920,Z4882,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),Z5582,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2378 112),Z6632,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z286,Z3437,(R (R Z7651 u21 21) u85 85),Z286⟩,⟨(R Z1145 u85 85),Z5068,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1936,Z5812,Z1936,Z1936⟩,⟨(R u113 Z2554 113),Z6855,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3707,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u122 Z1353 122),Z5224,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2045 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2777,Z7082,Z2777,Z2777⟩⟩,⟨⟨Z613,Z4172,Z613,Z613⟩,⟨(R u32 Z1579 32),Z5386,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2224,(R Z6328 u77 77),Z2224,Z2224⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7267,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z141,(R u48 (R u32 Z3274 32) 48),(R (R Z7489 u21 21) u85 85),Z141⟩,⟨Z972,Z4923,Z972,Z972⟩,⟨Z1817,Z5697,Z1817,Z1817⟩,⟨(R u48 Z2410 48),Z6747,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z308,Z3496,(R (R Z7673 u21 21) u85 85),Z308⟩,⟨(R Z1196 u85 85),Z5109,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1963,Z5849,Z1963,Z1963⟩,⟨Z2645,Z6918,Z2645,Z2645⟩⟩,⟨⟨Z497,Z3793,Z497,Z497⟩,⟨(R u123 Z1406 123),Z5261,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u57 Z2086 57),(R (R Z6122 u21 21) u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7113 u21 21) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z677,Z4584,Z677,Z677⟩,⟨(R u32 Z1629 32),Z5413,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2254 48),Z6416,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7313,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z179,Z3339,Z7525,Z179⟩,⟨Z1022,Z4973,Z1022,Z1022⟩,⟨Z1852,Z5738,Z1852,Z1852⟩,⟨(R u48 Z2461 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z3572,Z346,Z346⟩,⟨(R u96 Z1236 96),Z5145,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1993,Z5922,Z1993,Z1993⟩,⟨Z2675,Z6970,Z2675,Z2675⟩⟩,⟨⟨Z531,Z3831,Z531,Z531⟩,⟨(R u96 Z1458 96),Z5294,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2151,(R (R Z6188 u21 21) u85 85),Z2151,Z2151⟩,⟨Z2836,(R Z7189 u77 77),Z2836,Z2836⟩⟩,⟨⟨Z737,Z4745,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5486,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2305,(R (R Z6465 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3108,Z7353,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3397,(R (R Z7570 u21 21) u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1095,Z5045,Z1095,Z1095⟩,⟨Z1871,Z5775,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z6808,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z378,Z3644,Z378,Z378⟩,⟨Z1321,Z5183,Z1321,Z1321⟩,⟨Z2020,Z6000,Z2020,Z2020⟩,⟨Z2750,Z7040,Z2750,Z2750⟩⟩,⟨⟨Z557,Z3877,Z557,Z557⟩,⟨(R u96 Z1546 96),Z5334,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u122 Z2179 122),Z6272,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2887,(R (R Z7215 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z777,Z4812,Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5548,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2342,Z6536,Z2342,Z2342⟩,⟨Z3151,(R Z7405 u77 77),Z3151,Z3151⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3157 u121 121),(R Z7414 u77 77),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4847,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z5560,Z1753,Z1753⟩,⟨(R u48 Z2350 48),Z6568,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R (R u5 Z218 5) u21 21),Z3417,(R (R Z7577 u21 21) u85 85),(R (R u5 Z218 5) u21 21)⟩,⟨Z1121,Z5057,Z1121,Z1121⟩,⟨Z1900,Z5785,Z1900,Z1900⟩,⟨(R u113 Z2507 113),(R (R Z6820 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u89 Z1336 89),Z5191,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2026,Z6030,Z2026,Z2026⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7056 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z562,Z3882,Z562,Z562⟩,⟨(R u96 Z1557 96),Z5357,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2189,(R Z6294 u77 77),Z2189,Z2189⟩,⟨(R u122 Z2984 122),(R (R Z7231 u21 21) u85 85),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3233 u59 59),(R Z7453 u77 77),(R u65 Z115 65)⟩,⟨(R Z933 u81 81),Z4902,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1797,Z5603,Z1797,Z1797⟩,⟨(R u112 Z2389 112),Z6672,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z292,Z3455,(R (R Z7656 u21 21) u85 85),Z292⟩,⟨Z1166,Z5074,Z1166,Z1166⟩,⟨Z1950,Z5817,Z1950,Z1950⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨(R u89 Z1388 89),Z5236,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2061 112),Z6064,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2782,(R (R Z7095 u21 21) u85 85),Z2782,Z2782⟩⟩,⟨⟨Z621,Z4384,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5393,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2230,(R (R Z6356 u21 21) u85 85),Z2230,Z2230⟩,⟨(R u123 Z3033 123),(R Z7297 u77 77),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u112 (R u96 Z3306 96) 112),Z7500,(R (R Z162 u2 2) u3 3)⟩,⟨Z989,Z4932,Z989,Z989⟩,⟨Z1826,Z5712,Z1826,Z1826⟩,⟨(R u112 Z2431 112),Z6756,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u5 Z316 5),Z3505,Z7741,(R u5 Z316 5)⟩,⟨Z1201,Z5127,Z1201,Z1201⟩,⟨Z1971,Z5863,Z1971,Z1971⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6933 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z504,Z3811,Z504,Z504⟩,⟨(R u32 Z1430 32),Z5266,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2122,Z6140,Z2122,Z2122⟩,⟨Z2819,Z7145,Z2819,Z2819⟩⟩,⟨⟨Z693,Z4652,Z693,Z693⟩,⟨(R u32 Z1638 32),Z5452,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2269 112),Z6436,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3077 u59 59),(R (R Z7320 u21 21) u85 85),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z3355,Z7533,Z184⟩,⟨Z1028,Z4996,Z1028,Z1028⟩,⟨Z1858,Z5747,Z1858,Z1858⟩,⟨(R u112 Z2472 112),(R Z6787 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3617,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1245 96),Z5156,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,Z5958,Z2004,Z2004⟩,⟨Z2680,(R (R Z6976 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z539,Z3860,Z539,Z539⟩,⟨(R (R Z1516 u77 77) u85 85),Z5305,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u122 Z2165 122),Z6230,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2841,(R Z7195 u77 77),Z2841,Z2841⟩⟩,⟨⟨Z742,Z4760,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5502,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2312,(R (R Z6470 u21 21) u85 85),Z2312,Z2312⟩,⟨(R u57 Z3117 57),Z7364,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3179 u58 58),(R (R (R Z7425 u21 21) u77 77) u85 85),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z883,Z4862,Z883,Z883⟩,⟨Z1760,Z5564,Z1760,Z1760⟩,⟨(R u48 Z2361 48),Z6584,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z261,Z3424,Z7619,Z261⟩,⟨Z1138,Z5061,Z1138,Z1138⟩,⟨(R Z1920 u69 69),Z5792,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2516 113),(R (R Z6828 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z404,Z3675,Z404,Z404⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5198,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨Z2768,(R (R (R Z7070 u21 21) u77 77) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z567,Z3976,Z567,Z567⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2202,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2202,Z2202⟩,⟨(R u122 Z2989 122),(R (R Z7237 u21 21) u85 85),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u123 Z3248 123),(R Z7461 u77 77),(R u65 Z125 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4909,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1801,Z5652,Z1801,Z1801⟩,⟨(R u48 Z2403 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3462,(R (R Z7662 u21 21) u85 85),(R Z296 u69 69)⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨Z1955,Z5834,Z1955,Z1955⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6887,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3758,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1397 89),Z5248,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2070 112),Z6104,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2786,Z7101,Z2786,Z2786⟩⟩,⟨⟨Z628,Z4512,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5399,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u123 Z2235 123),Z6380,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 Z3043 123),(R Z7302 u77 77),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3320,(R (R Z7505 u21 21) u85 85),(R Z166 u3 3)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨Z1843,Z5721,Z1843,Z1843⟩,⟨(R u112 Z2435 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z332,Z3528,Z7769,Z332⟩,⟨(R u32 Z1216 32),Z5136,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1975,Z5869,Z1975,Z1975⟩,⟨Z2664,(R (R Z6947 u21 21) u85 85),Z2664,Z2664⟩⟩,⟨⟨Z509,Z3821,Z509,Z509⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2135 u121 121),Z6166,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z2823,Z7159,Z2823,Z2823⟩⟩,⟨⟨Z714,Z4733,Z714,Z714⟩,⟨(R u96 Z1644 96),Z5463,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2279 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R (R Z7334 u21 21) u85 85),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨Z188,Z3375,Z7540,Z188⟩,⟨Z1034,Z5007,Z1034,Z1034⟩,⟨Z1864,Z5757,Z1864,Z1864⟩,⟨(R u112 Z2476 112),Z6796,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z357,Z3632,Z357,Z357⟩,⟨(R u89 Z1283 89),Z5167,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2010,(R Z5970 u77 77),Z2010,Z2010⟩,⟨(R u113 Z2718 113),Z6994,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z544,Z3864,Z544,Z544⟩,⟨(R u32 Z1523 32),Z5313,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2169,Z6244,Z2169,Z2169⟩,⟨Z2865,Z7202,Z2865,Z2865⟩⟩,⟨⟨Z749,Z4768,Z749,Z749⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2326,(R (R Z6476 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3135,Z7378,Z3135,Z3135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3184 u58 58),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u65 Z65 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4874,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨(R u112 Z2375 112),Z6608,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z273 u2 2),Z3430,(R (R Z7646 u21 21) u85 85),(R Z273 u2 2)⟩,⟨(R Z1142 u85 85),Z5065,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1930,Z5809,Z1930,Z1930⟩,⟨(R u113 Z2551 113),Z6844,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3699,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 Z1348 122),Z5211,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2039 48),Z6048,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2774,(R Z7075 u77 77),Z2774,Z2774⟩⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,⟨(R u32 Z1575 32),Z5375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u123 Z2218 123),(R Z6322 u77 77),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7264,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u123 Z3254 123),(R Z7469 u77 77),(R u65 Z129 65)⟩,⟨Z967,Z4915,Z967,Z967⟩,⟨Z1813,Z5679,Z1813,Z1813⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z300,Z3491,(R (R Z7668 u21 21) u85 85),Z300⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨Z1959,Z5841,Z1959,Z1959⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6901,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5256,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u112 Z2076 112),Z6114,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2797,(R (R Z7110 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u5 Z638 5),Z4568,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1608 96),Z5407,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2248 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R (R Z7308 u21 21) u85 85),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z175,Z3333,(R (R Z7511 u21 21) u85 85),Z175⟩,⟨Z1017,Z4956,Z1017,Z1017⟩,⟨Z1847,Z5728,Z1847,Z1847⟩,⟨(R u48 Z2457 48),Z6773,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z336,Z3543,Z7803,Z336⟩,⟨(R u96 Z1229 96),Z5142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,Z5874,Z1990,Z1990⟩,⟨Z2672,Z6955,Z2672,Z2672⟩⟩,⟨⟨Z518,Z3828,Z518,Z518⟩,⟨(R u96 Z1452 96),Z5288,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨Z2833,(R (R Z7176 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z723,Z4741,Z723,Z723⟩,⟨(R u96 Z1648 96),Z5477,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2286 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u122 Z3093 122),(R (R Z7338 u21 21) u85 85),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨Z192,Z3393,Z7563,Z192⟩,⟨Z1039,Z5028,Z1039,Z1039⟩,⟨Z1868,Z5765,Z1868,Z1868⟩,⟨(R u112 Z2480 112),Z6801,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z372,Z3639,Z372,Z372⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5178,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2017,Z5990,Z2017,Z2017⟩,⟨Z2734,Z7010,Z2734,Z2734⟩⟩,⟨⟨Z548,Z3874,Z548,Z548⟩,⟨(R u32 Z1533 32),Z5331,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u122 Z2176 122),Z6254,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2876,Z7209,Z2876,Z2876⟩⟩,⟨⟨(R Z773 u77 77),Z4779,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨Z2333,(R (R Z6489 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3145,(R Z7401 u77 77),Z3145,Z3145⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u122 Z3201 122),(R Z7445 u77 77),(R u65 Z69 65)⟩,⟨Z923,Z4888,Z923,Z923⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5583,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),Z6640,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z287,Z3439,(R (R Z7652 u21 21) u85 85),Z287⟩,⟨(R Z1146 u85 85),Z5069,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1941,Z5813,Z1941,Z1941⟩,⟨(R u113 Z2555 113),Z6856,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨(R u48 Z2047 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2778,(R (R Z7083 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨Z614,Z4212,Z614,Z614⟩,⟨(R u32 Z1580 32),Z5388,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u123 Z2225 123),(R Z6332 u77 77),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u122 Z2998 122),Z7273,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨Z158,(R u48 (R u32 Z3280 32) 48),Z7491,Z158⟩,⟨(R Z984 u81 81),Z4926,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u48 Z2411 48),(R Z6749 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z309,Z3498,(R (R Z7677 u21 21) u85 85),Z309⟩,⟨(R Z1197 u85 85),Z5110,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1966,Z5852,Z1966,Z1966⟩,⟨Z2646,(R (R Z6920 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z498,Z3794,Z498,Z498⟩,⟨(R u32 Z1419 32),Z5262,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6124 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7114 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z678,Z4620,Z678,Z678⟩,⟨(R u32 Z1630 32),Z5414,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2255 48),Z6420,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,Z7314,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z180,Z3341,Z7527,Z180⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u48 Z2462 48),(R Z6783 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z347 u69 69),Z3613,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1238 96),Z5146,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1994,Z5934,Z1994,Z1994⟩,⟨Z2676,(R (R Z6972 u21 21) u85 85),Z2676,Z2676⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3832,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1476,Z5298,Z1476,Z1476⟩,⟨Z2154,Z6196,Z2154,Z2154⟩,⟨Z2837,(R (R (R Z7190 u21 21) u77 77) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z738,Z4751,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5488,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2306,(R (R Z6466 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3109,Z7354,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3399,(R (R Z7571 u21 21) u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨(R u5 Z1875 5),Z5777,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u112 Z2484 112),Z6809,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z379,Z3645,Z379,Z379⟩,⟨Z1324,Z5184,Z1324,Z1324⟩,⟨Z2021,Z6008,Z2021,Z2021⟩,⟨Z2754,(R (R Z7041 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z558,Z3878,Z558,Z558⟩,⟨(R u96 Z1547 96),Z5336,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2180,Z6274,Z2180,Z2180⟩,⟨Z2890,Z7221,Z2890,Z2890⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4819,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5550,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2343 u77 77),Z6540,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3152 u121 121),(R Z7406 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R Z7419 u77 77),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4848,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z5561,Z1756,Z1756⟩,⟨(R u48 Z2351 48),Z6572,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z247,Z3418,Z7590,Z247⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨Z1905,Z5786,Z1905,Z1905⟩,⟨(R u113 Z2509 113),(R (R Z6821 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3658,Z392,Z392⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5192,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2027,Z6034,Z2027,Z2027⟩,⟨Z2762,Z7060,Z2762,Z2762⟩⟩,⟨⟨Z563,Z3883,Z563,Z563⟩,⟨(R u96 Z1558 96),Z5361,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2191,(R Z6298 u77 77),Z2191,Z2191⟩,⟨(R u122 Z2985 122),(R (R Z7232 u21 21) u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3234 u59 59),(R Z7454 u77 77),(R u65 Z116 65)⟩,⟨(R Z934 u81 81),Z4903,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1798,Z5621,Z1798,Z1798⟩,⟨(R u112 Z2390 112),Z6676,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z293,Z3456,(R (R Z7659 u21 21) u85 85),Z293⟩,⟨Z1167,Z5078,Z1167,Z1167⟩,⟨Z1951,Z5828,Z1951,Z1951⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6864,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3719,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1389 89),Z5237,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2064 112),Z6080,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2783,Z7097,Z2783,Z2783⟩⟩,⟨⟨Z622,Z4400,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5394,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u123 Z2231 123),Z6362,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3034 123),(R Z7298 u77 77),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u112 (R u96 Z3309 96) 112),(R (R Z7502 u21 21) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨Z992,Z4935,Z992,Z992⟩,⟨Z1828,Z5713,Z1828,Z1828⟩,⟨(R u112 Z2432 112),Z6758,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3506,Z7742,Z320⟩,⟨(R u32 Z1209 32),Z5128,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z5864,Z1972,Z1972⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6934 u21 21) u77 77) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z505,Z3813,Z505,Z505⟩,⟨(R u32 Z1431 32),Z5267,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2130 u121 121),Z6148,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2820,Z7146,Z2820,Z2820⟩⟩,⟨⟨Z694,Z4716,Z694,Z694⟩,⟨(R u32 Z1639 32),Z5453,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2273 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3078 u58 58),Z7324,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨Z185,Z3357,Z7535,Z185⟩,⟨Z1029,Z5000,Z1029,Z1029⟩,⟨Z1859,Z5748,Z1859,Z1859⟩,⟨(R u112 Z2473 112),(R Z6788 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z353,Z3618,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5160,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2006,Z5960,Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R (R Z6977 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z3861,Z541,Z541⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2166,(R Z6236 u77 77),Z2166,Z2166⟩,⟨Z2843,(R Z7196 u77 77),Z2843,Z2843⟩⟩,⟨⟨Z743,Z4761,Z743,Z743⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2313,(R (R Z6472 u21 21) u85 85),Z2313,Z2313⟩,⟨(R u57 Z3118 57),Z7369,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3180 u58 58),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u65 Z62 65)⟩,⟨Z894,Z4863,Z894,Z894⟩,⟨Z1761,Z5565,Z1761,Z1761⟩,⟨(R u48 Z2362 48),Z6588,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z262,Z3425,(R (R Z7643 u21 21) u85 85),Z262⟩,⟨Z1139,Z5062,Z1139,Z1139⟩,⟨(R Z1922 u69 69),Z5794,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6840,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z405,Z3677,Z405,Z405⟩,⟨(R u89 Z1341 89),Z5201,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2032 48),(R Z6042 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2769,(R Z7072 u77 77),Z2769,Z2769⟩⟩,⟨⟨Z588,Z4012,Z588,Z588⟩,⟨Z1572,Z5369,Z1572,Z1572⟩,⟨Z2204,(R (R (R Z6303 u21 21) u77 77) u85 85),Z2204,Z2204⟩,⟨(R u122 Z2991 122),Z7249,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u123 Z3249 123),(R Z7462 u77 77),(R u65 Z126 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4910,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z5658,Z1808,Z1808⟩,⟨(R u48 Z2404 48),Z6734,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3467,(R (R Z7663 u21 21) u85 85),(R Z297 u69 69)⟩,⟨Z1184,Z5092,Z1184,Z1184⟩,⟨Z1956,Z5835,Z1956,Z1956⟩,⟨(R u113 Z2613 113),(R (R Z6889 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3759,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1398 89),Z5250,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2071 112),Z6106,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2787,Z7103,Z2787,Z2787⟩⟩,⟨⟨(R u5 Z632 5),Z4536,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1605 96),Z5402,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2237,Z6384,Z2237,Z2237⟩,⟨(R u123 Z3044 123),(R Z7303 u77 77),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨Z172,Z3324,(R (R Z7506 u21 21) u85 85),Z172⟩,⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1844,Z5723,Z1844,Z1844⟩,⟨(R u112 Z2436 112),Z6770,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z333,Z3531,Z7770,Z333⟩,⟨(R u32 Z1218 32),Z5137,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,Z5870,Z1976,Z1976⟩,⟨Z2669,Z6950,Z2669,Z2669⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨(R u96 Z1445 96),Z5284,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨Z2827,Z7162,Z2827,Z2827⟩⟩,⟨⟨(R Z719 u77 77),Z4734,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1645 96),Z5464,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2280 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u123 Z3086 123),(R (R Z7335 u21 21) u85 85),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨Z189,Z3384,Z7546,Z189⟩,⟨Z1036,Z5017,Z1036,Z1036⟩,⟨Z1865,Z5759,Z1865,Z1865⟩,⟨(R u112 Z2477 112),Z6797,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z359,Z3633,Z359,Z359⟩,⟨(R u89 Z1286 89),Z5170,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2014,Z5974,Z2014,Z2014⟩,⟨(R u113 Z2719 113),Z7001,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨(R u32 Z1530 32),Z5323,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u122 Z2170 122),(R (R Z6245 u21 21) u85 85),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2866,(R (R Z7203 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z767,Z4773,Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2327,(R (R Z6477 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3139,Z7383,Z3139,Z3139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u122 Z3189 122),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u65 Z66 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4875,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5576,Z1770,Z1770⟩,⟨(R u112 Z2376 112),Z6616,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z284,Z3433,(R (R Z7647 u21 21) u85 85),Z284⟩,⟨(R Z1143 u85 85),Z5066,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1931,Z5810,Z1931,Z1931⟩,⟨(R u113 Z2552 113),Z6847,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3703,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u122 Z1351 122),Z5217,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2041 48),Z6050,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2775,(R Z7076 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z600,Z4124,Z600,Z600⟩,⟨(R u32 Z1576 32),Z5378,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2219,(R Z6324 u77 77),Z2219,Z2219⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7265,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3261,(R Z7474 u77 77),(R u65 Z130 65)⟩,⟨Z968,Z4916,Z968,Z968⟩,⟨Z1814,Z5686,Z1814,Z1814⟩,⟨(R u48 Z2408 48),Z6742,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u5 Z302 5),Z3493,(R (R Z7669 u21 21) u85 85),(R u5 Z302 5)⟩,⟨Z1194,Z5105,Z1194,Z1194⟩,⟨Z1960,Z5842,Z1960,Z1960⟩,⟨(R u113 Z2617 113),(R Z6902 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z3763,Z492,Z492⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5257,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2807,(R (R Z7111 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z671,Z4572,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5408,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2249 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7310,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z176,Z3335,Z7522,Z176⟩,⟨Z1018,Z4960,Z1018,Z1018⟩,⟨Z1848,Z5731,Z1848,Z1848⟩,⟨(R u48 Z2458 48),(R Z6779 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z344,Z3564,Z7804,Z344⟩,⟨(R u96 Z1232 96),Z5143,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1991,Z5879,Z1991,Z1991⟩,⟨Z2673,(R (R Z6959 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,⟨(R u96 Z1456 96),Z5291,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2143,(R (R Z6185 u21 21) u85 85),Z2143,Z2143⟩,⟨Z2834,Z7180,Z2834,Z2834⟩⟩,⟨⟨Z735,Z4743,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5480,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2287 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,(R (R Z7339 u21 21) u85 85),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z193,Z3394,(R (R Z7568 u21 21) u85 85),Z193⟩,⟨Z1040,Z5030,Z1040,Z1040⟩,⟨Z1869,Z5767,Z1869,Z1869⟩,⟨(R u112 Z2481 112),Z6802,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z374,Z3641,Z374,Z374⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5181,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2018,Z5992,Z2018,Z2018⟩,⟨Z2748,Z7015,Z2748,Z2748⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨(R u32 Z1534 32),Z5332,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2177,Z6264,Z2177,Z2177⟩,⟨Z2878,Z7210,Z2878,Z2878⟩⟩,⟨⟨(R Z774 u77 77),Z4785,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5545,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2335,(R (R Z6492 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3146,(R Z7402 u77 77),Z3146,Z3146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u122 Z3202 122),(R Z7446 u77 77),(R u65 Z70 65)⟩,⟨Z926,Z4892,Z926,Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5584,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),Z6656,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z288,Z3451,(R (R Z7653 u21 21) u85 85),Z288⟩,⟨Z1147,Z5070,Z1147,Z1147⟩,⟨Z1943,Z5814,Z1943,Z1943⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6857,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z471,Z3710,Z471,Z471⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨(R u48 Z2048 48),(R (R Z6055 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2779,Z7087,Z2779,Z2779⟩⟩,⟨⟨Z616,Z4236,Z616,Z616⟩,⟨(R u32 Z1581 32),Z5389,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u123 Z2227 123),(R Z6348 u77 77),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3030 123),(R Z7293 u77 77),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨Z159,(R u48 (R u32 Z3283 32) 48),Z7492,Z159⟩,⟨(R Z985 u81 81),Z4927,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1820,Z5706,Z1820,Z1820⟩,⟨(R u112 Z2428 112),Z6750,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z310,Z3500,(R (R Z7681 u21 21) u85 85),Z310⟩,⟨(R Z1198 u85 85),Z5113,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1967,Z5857,Z1967,Z1967⟩,⟨Z2647,Z6923,Z2647,Z2647⟩⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨(R u32 Z1420 32),Z5263,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2110,Z6130,Z2110,Z2110⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7117 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨(R u32 Z1632 32),Z5415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2259 48),Z6424,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7315,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z181,Z3351,Z7530,Z181⟩,⟨Z1024,Z4992,Z1024,Z1024⟩,⟨Z1854,Z5744,Z1854,Z1854⟩,⟨(R u48 Z2465 48),(R Z6784 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z348 u69 69),Z3614,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1241 96),Z5147,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1996,Z5951,Z1996,Z1996⟩,⟨Z2677,(R (R Z6973 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3854,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1482,Z5301,Z1482,Z1482⟩,⟨(R Z2159 u58 58),Z6202,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2838,(R Z7192 u77 77),Z2838,Z2838⟩⟩,⟨⟨Z739,Z4754,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5497,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2308,(R (R Z6467 u21 21) u85 85),Z2308,Z2308⟩,⟨(R u57 Z3111 57),Z7355,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3412,(R (R Z7572 u21 21) u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1113,Z5053,Z1113,Z1113⟩,⟨(R u5 Z1886 5),Z5778,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u112 Z2485 112),Z6812,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z380,Z3647,Z380,Z380⟩,⟨(R (R Z1330 u25 25) u58 58),Z5185,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2022,Z6012,Z2022,Z2022⟩,⟨(R (R Z2755 u50 50) u53 53),Z7047,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,⟨(R u96 Z1548 96),Z5337,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u122 Z2181 122),Z6276,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z2891,(R (R Z7228 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4820,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5555,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2344 u77 77),Z6548,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3153 u121 121),(R Z7407 u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34750 ok34750)
