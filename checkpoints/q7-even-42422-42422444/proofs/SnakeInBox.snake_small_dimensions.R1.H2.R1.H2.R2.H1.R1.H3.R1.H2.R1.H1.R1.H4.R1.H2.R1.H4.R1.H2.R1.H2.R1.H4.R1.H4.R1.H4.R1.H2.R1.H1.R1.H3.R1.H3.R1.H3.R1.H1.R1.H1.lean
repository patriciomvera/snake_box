import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s40531 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506473) (lf 945863679390810126) (lf 1106053)) (node (lf 100617059360903) (lf 8043555122140730982430) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 8855365006862502707272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056857) (lf 1157533966891794468) (lf 1056857) (lf 1056857))) (node (node (lf 42334217707533) (lf 3482023) (lf 9076707893861119770646) (lf 42334217707533)) (node (lf 130303739125901) (lf 783718702595293224) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053955576194228418) (lf 981902374967394390) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040943787) (lf 108862456627270) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 9297870661063897497616) (lf 765702104794087460) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 918828890439909420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130453186) (lf 1157515273583230988) (lf 119861130453186) (lf 119861130453186)) (node (lf 974931) (lf 7453160220494521352200) (lf 974931) (lf 974931))) (node (node (lf 8117414157133615939732) (lf 918817895323631640) (lf 1071950177588068394) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 1080962875072053300) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 945844442366623764) (lf 14564270233) (lf 14564270233)) (node (lf 1153060608667254972) (lf 7453250294686092181516) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 1108000964973576206) (lf 13355786375)) (node (lf 57727112224777) (lf 8043591150937750011934) (lf 57727112224777) (lf 57727112224777)) (node (lf 179225630408775) (lf 1080973870188331080) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 1157532867514368038) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 7305658335394219212826) (lf 7527046286980976582788)) (node (lf 61027123585067) (lf 7822320299542938452008) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629963) (lf 141296371245064) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823917) (lf 1157552661676752978) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963857191877664902) (lf 9150404794865009737744) (lf 1071946879053185060) (lf 963857191877664902)) (node (lf 12416639127) (lf 7896026214343152943150) (lf 12416639127) (lf 12416639127)) (node (lf 117112149942421) (lf 1107974028415385612) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511223) (lf 8560235080896750436360) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798350) (lf 7822131141761518780444) (lf 1107993268660912196) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 1157516373765963798) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 909804098730672140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3424585) (lf 891794098267668500) (lf 110511187370119)) (node (lf 128104447385737) (lf 837756400565698590) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 9298239989218691383372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1157532867782803498) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 981894683016511560) (lf 7748524308352129875994) (lf 44533509398537)) (node (lf 1071961176731410602) (lf 8855392010868080934952) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 61028197556295) (lf 738678858701897736) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 1157560359734657128) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 32437673631771) (lf 927820696531877904) (lf 909818391979180070) (lf 32437673631771)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 107762944606222) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 6124985642184786214924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 819740902544556060) (lf 1062960570519355466) (lf 1351717)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 738678859909857306) (lf 8389369885) (lf 8389369885)) (node (lf 3326229) (lf 81372047900686) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454317793767399558) (lf 3490145) (lf 7748380190965030502422) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 8855401012569777553438) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 9298239990318203011150) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 1157540566109143108) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525703317) (lf 5829873768000938803216) (lf 1071941381897699354) (lf 117108525703317)) (node (lf 11879686289) (lf 8855220876281263800364) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1157555955245629448) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 17247977588) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119859250970779) (lf 8855148807692109463576) (lf 9076689890457726533674) (lf 119859250970779)) (node (lf 67623924883483) (lf 819754096684089396) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401685) (lf 135250735710222) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 8559982881516640485388) (lf 8389615675) (lf 8389615675))) (node (node (lf 810742502202318980) (lf 8043744272225569259548) (lf 127551537053800) (lf 810742502202318980)) (node (lf 2105521) (lf 963872583295090746) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 1062938033081122842) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 1044925280483049486) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 10000343173) (lf 3391789) (lf 945864778902454286) (lf 10000343173)) (node (lf 1035927981531660455) (lf 6862972508620426952734) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125908377247941) (lf 7896161336625625464904) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 1044925284308811812) (lf 1827033) (lf 1827033))) (node (node (lf 95118293082253) (lf 3277173) (lf 9076843001849941131286) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 8855256902879259574312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 1117010363788755030) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 141300532723782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047979033116695) (lf 6862963493724590800912) (lf 8781541981979301953572) (lf 1252047979033116695)) (node (lf 12685058197) (lf 9150512896649229615148) (lf 12685058197) (lf 12685058197)) (node (lf 64327135158293) (lf 1157518572118163468) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131061) (lf 7231862342004387381256) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 8043744270026546003992) (lf 93466676592682) (lf 17044242358287)) (node (lf 12685107357) (lf 8855274924974350483510) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 1062938032678469652) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 765688910654554124) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 891803995751907463) (lf 3178821) (lf 129750157590542) (lf 891803995751907463)) (node (lf 101716168335525) (lf 8043600158137004769310) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007486189767) (lf 8043708269816829296716) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906709733) (lf 945847192018108454) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863553039) (lf 3506557) (lf 747682208726433818) (lf 43433863553039)) (node (lf 61026049777679) (lf 9150485872852442087464) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 141302814277665) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 141301337981010) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 7896107262643771342864) (lf 1107975676474867748) (lf 1253401)) (node (lf 12819292327) (lf 8043618181331607306286) (lf 12819292327) (lf 12819292327)) (node (lf 8117540287063797563540) (lf 88520618311694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775308983) (lf 74774978920456) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 909835984567877702) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 963870384271835190) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867162) (lf 909815645481811990) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 9076743917160580661260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 945837293796212756) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 7600977379558972555294) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964805) (lf 1135019264740130892) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 945849391041364010) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316510998665) (lf 981902379597906006) (lf 909811794909413402) (lf 97316510998665)) (node (lf 3288719377) (lf 8855419032465845207080) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330887) (lf 1157518571849728008) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192090799) (lf 129753177555052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3959676955) (lf 1080943083862753296) (lf 91267653337126) (lf 3959676955)) (node (lf 8120639529) (lf 954858786970566702) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 111061479538702) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 666609718449569804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160531650773029) (lf 8855274910680699322396) (lf 111058862637130) (lf 160531650773029)) (node (lf 1564857) (lf 918836587021303866) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 765700457674129434) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 82471559544846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 352269) (lf 3211625) (lf 8781415873493153955862) (lf 352269)) (node (lf 59927477723173) (lf 9150566932148176764958) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 1135020364251758670) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 107762944999492) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339626117) (lf 7822122127965194256400) (lf 7231871364596804927524) (lf 99516339626117)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1157560353292206088) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 6124949611188743929864) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069845) (lf 7895963151853741735960) (lf 8781559999676346351658) (lf 51129237069845)) (node (lf 12685107355) (lf 7896107282434980642868) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 8658042894) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 693631316616495116) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1026919682631049348) (lf 9298140883638609985564) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630403) (lf 981886981804605498) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 88521021751322) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 90168141053966) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 11074117765) (lf 3424565) (lf 1044946171204288526) (lf 11074117765)) (node (lf 1384489) (lf 8043564129339985739806) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 8043744296414825070664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105565) (lf 90170758955044) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 3424633) (lf 1107967979625021462) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7600896320263237877800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1080983765792981082) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868428) (lf 1157554860163170378) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615582834823) (lf 9150368766067990708240) (lf 7748542328248197529636) (lf 100615582834823)) (node (lf 846777897163456660) (lf 9150666019036560490540) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327135043605) (lf 1157533965281181708) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 7453250292487068925960) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915343) (lf 1116976278928293912) (lf 891820486546735172) (lf 52228882915343)) (node (lf 16980091061) (lf 900819989488533558) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 141297177231380) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 9076680866765797359628) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 8188231694) (lf 40134926016521)) (node (lf 128104984289447) (lf 7379535385880762466334) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007083520135) (lf 927853681880711244) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 1157554857747251238) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3441023) (lf 8781415875692177211418) (lf 43433863667727)) (node (lf 131403519221927) (lf 9298077839840896450600) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097464460) (lf 10805583988) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 141301338030162) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84628054252200188107194376) (lf 900799098767605776) (lf 765703203903062054) (lf 84628054252200188107194376)) (node (lf 16577388711) (lf 7896107279136445759534) (lf 16577388711) (lf 16577388711)) (node (lf 48934106488855) (lf 88521021014030) (lf 48934106488855) (lf 48934106488855)) (node (lf 136356019486902) (lf 765688905285615628) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 270367) (lf 9297915703657241051164) (lf 945864781586907206) (lf 270367)) (node (lf 12819292335) (lf 9150666024534118629430) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 1062938032812687382) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 9076861010750892507148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3424597) (lf 1071938083362816020) (lf 92919001391241)) (node (lf 102816082665643) (lf 7896134291938117009438) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 9150548944137946316878) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642281) (lf 1157555957527330858) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 136352529105016) (lf 9076743924857162055706) (lf 1220629)) (node (lf 3288670225) (lf 9150666016837537234984) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 1157536164036034568) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 141303082860652) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 102815008792731) (lf 6198808653873847435288) (lf 9076680883258471776298) (lf 102815008792731)) (node (lf 12416639129) (lf 963865986225324078) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 127554154201102) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 7748308127873434304524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95119098552453) (lf 8043681221830785957916) (lf 1062964968565866578) (lf 95119098552453)) (node (lf 1548473) (lf 9150512904345811009594) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 891801247240732698) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 84670180179982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 614415) (lf 3211631) (lf 7453367393773962166294) (lf 614415)) (node (lf 90673421238059478307602444) (lf 1080950780444147742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296258696) (lf 981901275455766612) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855486620552901755048) (lf 141300398506052) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810733705035423876) (lf 6641539514444890226704) (lf 7305676355290286866468) (lf 810733705035423876)) (node (lf 1491124) (lf 9297996777246626889772) (lf 1491124) (lf 1491124)) (node (lf 7583965201) (lf 141296639524876) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 8707493781512778776584) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127663781805736280084) (lf 7379517368183718068248) (lf 8560235099588448108586) (lf 85837127663781805736280084)) (node (lf 12550758555) (lf 927840487741177908) (lf 12550758555) (lf 12550758555)) (node (lf 14564384981) (lf 725164212334313492) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 7231871351402665394188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 161631833489447) (lf 1134992876461064220) (lf 161631833489447) (lf 161631833489447)) (node (lf 46734412161093) (lf 9298276008120105762874) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 88521021800474) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 882798990016725006) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 13221798021) (lf 3350935) (lf 111058862293006) (lf 13221798021)) (node (lf 57727112241189) (lf 783713205037154334) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 963880279876485192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153043565163249824) (lf 141298251022372) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 918820095555379332) (lf 3539321) (lf 7748371185964799000602) (lf 918820095555379332)) (node (lf 61026184060967) (lf 9297996775047603634216) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 9298276037806919712880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 141300801110090) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532423) (lf 9297969740255699828752) (lf 909817292870205476) (lf 118208171532423)) (node (lf 65424633159703) (lf 1135001672554086444) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 1157554856002420748) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431767) (lf 6862900449926877265948) (lf 945863681672626244) (lf 52231030431767)) (node (lf 4228341815) (lf 8855364996966898057270) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 141297177280532) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 891789699818504204) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 693635714663006228) (lf 84122371432583)) (node (lf 97318121808009) (lf 8043618172535514284062) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023044231) (lf 8855419052257054507084) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 141298385190950) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 878304192522305566) (lf 7305793443383040573466) (lf 44531361898509)) (node (lf 131404458746023) (lf 8855364989270316662824) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 141296371089416) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 1157555961688080488) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161576584) (lf 7896134284241535614992) (lf 882796794214907942) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 918829989951537198) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 91270269943822) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440393833) (lf 1062926485121253388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319071) (lf 6862972507520915324956) (lf 9076743951245441122378) (lf 1319071)) (node (lf 516153) (lf 1135007170112225334) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 141297311449110) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 76974002176012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6272586621870053474326) (lf 6198790635083801870468)) (node (lf 128654538801323) (lf 927828393113272350) (lf 128654538801323) (lf 128654538801323)) (node (lf 99135754527527676485877768) (lf 9150566958536455831630) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 93469293887530) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1243022086335823893) (lf 7600743184681767469072) (lf 1044919784133427226) (lf 1243022086335823893)) (node (lf 11879702697) (lf 1116985075021316136) (lf 11879702697) (lf 11879702697)) (node (lf 122059683872966) (lf 1157552656710696968) (lf 122059683872966) (lf 122059683872966)) (node (lf 1080995317913600174) (lf 130852689231982) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 102265185861787) (lf 6420178589958019465240) (lf 8560181056392919564330) (lf 102265185861787)) (node (lf 16711622837) (lf 9298239972726016966702) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 130852689133582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523849851) (lf 6051225687487578062860) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905424130181) (lf 918820094346887196) (lf 1071972168223277138) (lf 125905424130181)) (node (lf 1515697) (lf 8043744288718243676218) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 945844442769276954) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 882795691481792526) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3375473) (lf 9076689879462610255894) (lf 1155085)) (node (lf 103915460059301) (lf 7600842277067709333544) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 1135023662786642004) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 1157552660871446598) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248516) (lf 7895918111459421437968) (lf 8707628904894762926116) (lf 954862087519248516)) (node (lf 64324987297813) (lf 8043699245025388494892) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 1157507577001721868) (lf 120410953392339) (lf 120410953392339)) (node (lf 974965) (lf 909801896485699592) (lf 974965) (lf 974965))) (node (node (lf 121506572230797) (lf 819738703521300504) (lf 1044928579823796266) (lf 121506572230797)) (node (lf 8389107771) (lf 963869284760207412) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1157532866306408468) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 747674511742386188) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005338443943) (lf 8043537107742221467678) (lf 127005338443943) (lf 127005338443943)) (node (lf 178126521434181) (lf 9150503904843137646664) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 1157518573728776228) (lf 778321) (lf 778321)) (node (lf 3326247) (lf 1044928579017981966) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1597575) (lf 3522857) (lf 107759924707342) (lf 1597575)) (node (lf 127005875364007) (lf 9297933719155262193694) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 9150512912042392404040) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 1157536165915082788) (lf 663585) (lf 663585))) (node (node (lf 42334217805837) (lf 3506545) (lf 909809596288811030) (lf 42334217805837)) (node (lf 97318390243469) (lf 7379517376979811090472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173263995074) (lf 9150666042126304673878) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15772246187) (lf 141300532674630) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 711647914417700880) (lf 8560172045895129923620) (lf 47832447000599)) (node (lf 12416622757) (lf 7896134299634698403884) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 747686058225090572) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 7748308125674411048968) (lf 1007699) (lf 1007699))) (node (node (lf 8117414157133615939724) (lf 927825094578389016) (lf 9076870034442821681194) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 1116991672091082804) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1157540562887917588) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 8707628891700623392780) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 115456908869646) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 810734802801426462) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167279687) (lf 9298276015816687157320) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892547) (lf 891803996489564198) (lf 1892547) (lf 1892547))) (node (node (lf 2080514063) (lf 3416479) (lf 7748380193164053757978) (lf 2080514063)) (node (lf 61026049810447) (lf 7896107275837910876200) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849485) (lf 88520082333708) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 1157554860700041298) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419859607) (lf 819734305474789392) (lf 1071946879455838244) (lf 963870386419859607)) (node (lf 16577405111) (lf 9150404811357684154414) (lf 16577405111) (lf 16577405111)) (node (lf 119311307415701) (lf 1157560353560641548) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528440148023) (lf 945830696323792904) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550765582) (lf 7895918118056491204636) (lf 7748542346939895201862) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 8855401025763917086774) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 1157518572789252118) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 8560235083095773691916) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261111943) (lf 3457353) (lf 909808496374530068) (lf 110512261111943)) (node (lf 128104984289417) (lf 7600959365160463040542) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466157489704943750) (lf 1080976069211586636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1157533967294447658) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072140) (lf 109964250038344) (lf 891797396399898650) (lf 82209907429036952849072140)) (node (lf 1071961176731410598) (lf 8855401018067335692328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 43435743043599) (lf 1157515273314795528) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 127554154348648) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 50029859676187) (lf 954842294296150032) (lf 9076707902657212792870) (lf 50029859676187)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 141300398063630) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305946681) (lf 7231790286609372577804) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29140078370853) (lf 7379535384781250838556) (lf 9076870052035007725642) (lf 29140078370853)) (node (lf 401441) (lf 7600977394952135344186) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 1157515274522755098) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 693636807732150286) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7305676347593705472022) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 9298122870339612098590) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 1080977168723214414) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 1157552660737228868) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190661) (lf 6198808649475800924176) (lf 1107970178648277018) (lf 99516071190661)) (node (lf 16174686381) (lf 783720901618548780) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 88519813791752) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 141303753949302) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286173) (lf 711652312464211992) (lf 891806192895574058) (lf 1286173)) (node (lf 11584834534455803985946) (lf 8043618184630142189620) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901719) (lf 141303753916430) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 8707556834106585333772) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1026919682631073957) (lf 963856090620674076) (lf 1108013059870212200) (lf 1026919682631073957)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 1157554856941944858) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 1062939679260966926) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 11074084997) (lf 3457325) (lf 108859436351502) (lf 11074084997)) (node (lf 1035923583082487942) (lf 7379481342685233922078) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111747289221) (lf 8855392028460266979400) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 1157552658589745188) (lf 2105567) (lf 2105567))) (node (node (lf 112710479126669) (lf 3252619) (lf 1044917585110171670) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 9150404808059149271080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 1135024762298269782) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 945866983227408458) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301511) (lf 7600842263873569800208) (lf 891802893958037540) (lf 87421443301511)) (node (lf 12148056213) (lf 9298086849239174463532) (lf 12148056213) (lf 12148056213)) (node (lf 64327403610181) (lf 882794047046451212) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566549) (lf 7231871349203642138632) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870935) (lf 8855401009271242670104) (lf 1107978975009751082) (lf 34636696870935)) (node (lf 16980091067) (lf 7896107283534492270646) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1157554856539291668) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186097745982) (lf 7305793435686459179020) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3195205) (lf 129750560243726) (lf 1122313)) (node (lf 92919941079177) (lf 8855256897381701435422) (lf 92919941079177) (lf 92919941079177)) (node (lf 113812943986823) (lf 8855365009061525962828) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 1157540564095877158) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 3539325) (lf 7305676349792728727578) (lf 3154370575)) (node (lf 61027123585039) (lf 9298059825442386935848) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629901) (lf 141303082745889) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 1108000967859552338) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 8043681215233716191248) (lf 7305676356389798494246) (lf 13745439023113)) (node (lf 12819292311) (lf 8855274920576303972398) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573217428) (lf 141297176444942) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 135805189939383) (lf 693631310173945868) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581619609754) (lf 711654511487467548) (lf 8781596043866528170054) (lf 999903581619609754)) (node (lf 12819325111) (lf 8855419040162426601526) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 945844442500841494) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 945832895749701644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 1044916485195890708) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 8043699237328807100446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259987013) (lf 8855392031758801862734) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1157540564364312618) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96767761850508) (lf 119859854688346) (lf 909811795312066586) (lf 96767761850508)) (node (lf 7583703087) (lf 9150566937645734903848) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 1157532865501102088) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192058031) (lf 141303082811500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6107160603) (lf 1116971880881782800) (lf 7305793452179133595690) (lf 6107160603)) (node (lf 8120639513) (lf 8043744282121173909550) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 141300800765966) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 666609718852222988) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 160532187643941) (lf 9150422815860589019164) (lf 1107996567195795530) (lf 160532187643941)) (node (lf 1564849) (lf 7896134307331279798330) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1157518573057687578) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 738675003700232206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 614413) (lf 3309929) (lf 765694407810039830) (lf 614413)) (node (lf 59926403915789) (lf 9298140884738121613342) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 9150548947436481200212) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 141300398456900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525670533) (lf 8043483056850111528976) (lf 747687705881919524) (lf 117108525670533)) (node (lf 12550856885) (lf 7896044227642150830124) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 88519813840904) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 7231754255613330292744) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537051025421) (lf 8043537104443686584344) (lf 909820591002435626) (lf 33537051025421)) (node (lf 103916399583387) (lf 900818889976905780) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 17247977486) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 738667312487628812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368103) (lf 981870489130188828) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 141297579884570) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 945847186716147726) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221601413) (lf 3359031) (lf 1062960569982205966) (lf 13221601413)) (node (lf 26940786663461) (lf 8855220868584682405918) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 8855401035659521736776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810593) (lf 141298250973220) (lf 1810593) (lf 1810593))) (node (node (lf 112711552835717) (lf 3449251) (lf 82471560314902) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 8043618178033072422952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9298276025712291807322) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639378441600868396) (lf 1071967772794011722) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118207768879239) (lf 783705508455759888) (lf 8707773020082839044132) (lf 118207768879239)) (node (lf 1499191) (lf 9298239971626505338924) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1157540562351046668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 765686711228645384) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52231030431771) (lf 1134990677437808664) (lf 909834884653596740) (lf 52231030431771)) (node (lf 12684992669) (lf 7896125297933001785398) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1107974028952256532) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 882782500966400012) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 135248118464526) (lf 40134926082057)) (node (lf 101716168335497) (lf 7527109338470707314718) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023109831) (lf 8855392030659290234956) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 1071947981584711718) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3506559) (lf 765696606833295386) (lf 1187857)) (node (lf 105015105904807) (lf 918826691416653864) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062970472097415308) (lf 725156514947497992) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 1062977066213671016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84122774184073) (lf 7600977371862391160848) (lf 765703204305715238) (lf 84122774184073)) (node (lf 16577388695) (lf 8855337970971087274030) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003847) (lf 141297579147278) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028512710705334) (lf 909804095508955148) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 270365) (lf 6862963500321660567580) (lf 1107994367904088134) (lf 270365)) (node (lf 12819292319) (lf 1080963974583681078) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1157554856673509398) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 1062926486061547532) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 1107966880113393684) (lf 110511187435657)) (node (lf 129205167038635) (lf 8043708244528061857822) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259986953) (lf 9298122896727891165262) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 93469293838378) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004497941) (lf 138551552360572) (lf 945840592331096090) (lf 29139004497941)) (node (lf 7583703081) (lf 9298239969427482083368) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 945844441561317384) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913796814) (lf 141303217029230) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 120407194837147) (lf 6862891440528599253016) (lf 882798993640816682) (lf 120407194837147)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 141302814277646) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315055288) (lf 8707538819708075819020) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 125905692598437) (lf 900805695837372444) (lf 1062964968968519762) (lf 125905692598437)) (node (lf 1548465) (lf 9298086856935755857978) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1157533966220705818) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 1107970178647539726) (lf 3522841) (lf 3522841)))) (node (node (node (lf 352283) (lf 3244399) (lf 882787998524538902) (lf 352283)) (node (lf 97318390292645) (lf 1116979577463177246) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 9298239993616737894484) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150634525732254580904) (lf 909835987185123398) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954848893111279748) (lf 6715326490739862650896) (lf 7453250307880231714852) (lf 954848893111279748)) (node (lf 1523892) (lf 7527172396562072010796) (lf 1523892) (lf 1523892)) (node (lf 1728595) (lf 725160913262510092) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 630578722407284744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85837127663781805736280076) (lf 7896026202248525037592) (lf 945849388021465130) (lf 85837127663781805736280076)) (node (lf 855787295844155546) (lf 9298113875234985246772) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384969) (lf 747686058761961492) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 7305658327697637818380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 161631833538599) (lf 6715371534432717832222) (lf 161631833538599) (lf 161631833538599)) (node (lf 1459212463857270853) (lf 1116994970625966138) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 141297579933722) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 891806189405683726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 1044950569250865166) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 6862999530218191224862) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 8855419050058031251528) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 765703206922960934) (lf 1892581) (lf 1892581))) (node (node (lf 918828891648401540) (lf 3187075) (lf 738675009069023258) (lf 918828891648401540)) (node (lf 34637770743847) (lf 837761898123837480) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 1117024657439916144) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127639725) (lf 1157560357721391178) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 810727106220032016) (lf 945846089486581796) (lf 118209782210711)) (node (lf 11437260579666835849238) (lf 7600869301964008489006) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311307530389) (lf 1157555955514064908) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 909801899304763400) (lf 8523817079) (lf 8523817079))) (node (node (lf 86440483642843358226989070) (lf 7379409283991684235292) (lf 9076743947946906239044) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 9150512902146787754038) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 725164212468531222) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 9076689873965052117004) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454791) (lf 3293511) (lf 8781388850795878055956) (lf 92918464454791)) (node (lf 128104984289445) (lf 8855274911780210950174) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466157489772093634) (lf 9298140910026889052236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1107976778603741222) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 981891931754414110) (lf 882790197145141274) (lf 26939175854089)) (node (lf 855780697969082534) (lf 9150512894450206359592) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028331806791) (lf 1157506477221642248) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 127554154299496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7969822190145161560200) (lf 8855364976076177129488) (lf 891803993469665318) (lf 7969822190145161560200)) (node (lf 9076653869361651826838) (lf 7822347324439237607470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 141298384551950) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440393817) (lf 76973598687244) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319069) (lf 8043564128240474112028) (lf 945866980610162762) (lf 1319069)) (node (lf 516145) (lf 7896107285733515526202) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1157560354231730198) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 1107962482335334412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379382255801213173892) (lf 3408225) (lf 9076491721079005593622) (lf 7379382255801213173892)) (node (lf 128655344107691) (lf 8043735266125826129950) (lf 128655344107691) (lf 128655344107691)) (node (lf 99135754527527676485861384) (lf 9298140911126400680014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 141298653675562) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039680132481045) (lf 7822104113566684741648) (lf 1062934182240288794) (lf 1243039680132481045)) (node (lf 11879702673) (lf 1134999473530830888) (lf 11879702673) (lf 11879702673)) (node (lf 130855776895174) (lf 1062938031873163272) (lf 130855776895174) (lf 130855776895174)) (node (lf 1080995317645164718) (lf 141303217078382) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119857371906203) (lf 6862900447727854010392) (lf 8707755008982864412714) (lf 119857371906203)) (node (lf 16711622825) (lf 1080959576537169966) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 141303216979982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 6125012663782550487052) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99517413499013) (lf 8043708243428550230044) (lf 1108000964973854802) (lf 99517413499013)) (node (lf 1515681) (lf 8855401027962940342330) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 1157540563290570778) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 891802890870751246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1946296333) (lf 3408241) (lf 891795197779296278) (lf 1946296333)) (node (lf 95119232770189) (lf 7895990182247599030312) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 8855419057754612645974) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 1157554859894734918) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309060) (lf 8043492064049366286352) (lf 8781415881189735350308) (lf 7822230220957885309060)) (node (lf 11363464596172608667668) (lf 8855355984270085161004) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 981902380739748034) (lf 725164211797442572) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1007733) (lf 945830694041534472) (lf 1007733) (lf 1007733))) (node (node (lf 103914386137229) (lf 8043618169236979400728) (lf 1044928580226449450) (lf 103914386137229)) (node (lf 4094074909) (lf 981883683269722164) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 891801246838079508) (lf 16711885013) (lf 16711885013)) (node (lf 140754468831452) (lf 9076545758776975998988) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 100616656707719) (lf 9150341752166807830558) (lf 100616656707719) (lf 100616656707719)) (node (lf 178126521466949) (lf 9298077857433082495048) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 882795697723179044) (lf 761945) (lf 761945)) (node (lf 3408169) (lf 93466273333262) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 13020217476) (lf 3195179) (lf 107760327360526) (lf 13020217476)) (node (lf 127005338427527) (lf 774706005782396958) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 9298086864632337252424) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 945846092506480676) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 86321394720901) (lf 3539313) (lf 9076743922658138800150) (lf 86321394720901)) (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398212802) (lf 1080981566769725526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1071986469458493610) (lf 1107994370789785670) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447049751) (lf 8043537100045640073232) (lf 9076680879959936892964) (lf 47832447049751)) (node (lf 12416622741) (lf 8043708252224643252268) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158341) (lf 1157516373094875148) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 9076473698983914684424) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615890572) (lf 8043735262827291246616) (lf 1071950177990721578) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 1135006070600597556) (lf 12685107381) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 1044923634168954900) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243663423) (lf 765688910251900940) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 127551134302222) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 6863008537417445982238) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167328839) (lf 1117002667207360584) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925315) (lf 1157533967026012198) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3441021) (lf 747682208323780634) (lf 25840603766799)) (node (lf 34637770711055) (lf 8043681228427855724584) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 141300532297761) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 1157555960211685458) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386017198214) (lf 8043618164838932889616) (lf 1107975676206415908) (lf 963870386017198214)) (node (lf 101717107859607) (lf 819750798149206062) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 88520082276364) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 945830696726446088) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771900802187414) (lf 8043492070646436053020) (lf 909835984165224518) (lf 855771900802187414)) (node (lf 4228243487) (lf 9150548930943806783542) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867210) (lf 882794047717539862) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 8707809035685718540300) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 3490121) (lf 909808496777183252) (lf 84122371432581)) (node (lf 6789194545579406164104) (lf 8043681222930297585694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 909820594022334506) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072136) (lf 112163273293900) (lf 9076689881661633511450) (lf 82209907429036952849072136)) (node (lf 1071961176664260774) (lf 9150548923247225389096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61029271330891) (lf 747686057956655112) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648379043718479918) (lf 141302814425192) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 6107144219) (lf 963849493550907408) (lf 909818392381833254) (lf 6107144219)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 108862456250382) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 7748299120674179547148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1315079681447624741) (lf 7527109337371195686940) (lf 1071967770176766026) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 8043699252721969889338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 747686059164614682) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 765694402843820046) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122893) (lf 3539297) (lf 7453250300183650320406) (lf 122893)) (node (lf 59926403964941) (lf 963857190132301854) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 9298276019115222040654) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 1157554859760517188) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108257235077) (lf 6862891436130552741904) (lf 84670583570458) (lf 117108257235077)) (node (lf 11879653521) (lf 7896026213243641315372) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 141296371925000) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184944) (lf 630578715562180616) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944730714125) (lf 6641584554839210524696) (lf 7748542331546732412970) (lf 15944730714125)) (node (lf 11585104751533025091626) (lf 8855274923874838855732) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973385289) (lf 8187551758) (lf 5973385289) (lf 5973385289)) (node (lf 8523833435) (lf 693631316213841932) (lf 8523833435) (lf 8523833435))) (node (node (lf 1026915284316102788) (lf 8855419025868775440412) (lf 1108015258893467756) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 1071945232335880218) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 90167738400782) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 13221568645) (lf 3506477) (lf 108859839004686) (lf 13221568645)) (node (lf 1035927981128999046) (lf 7600842271570151194654) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826977) (lf 1157554857613033508) (lf 1826977) (lf 1826977))) (node (node (lf 112711552868493) (lf 3375481) (lf 9076870023447705403414) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 819747499614322728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 9150666044325327929434) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1157540566511796298) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985504407) (lf 7895990169053459496976) (lf 9076689887159191650340) (lf 100615985504407)) (node (lf 101716973625493) (lf 927836089694666796) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045637) (lf 1157532865769537548) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 7453232278088559411208) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 963853891597418520) (lf 7453376426261984362564) (lf 52228882915351)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1071945231933227028) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 7748515293456293724172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 130850071887886) (lf 22541666230281)) (node (lf 128104447402149) (lf 9150404802561591132190) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 9150512914241415659596) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1044926383820439590) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 3359103) (lf 7748398207562563272730) (lf 5301854223)) (node (lf 97318524510375) (lf 900812292907139112) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097464516) (lf 141303216980001) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 1157560358258262098) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84628054252200188107210772) (lf 9150485859658302554128) (lf 7453250308979743342630) (lf 84628054252200188107210772)) (node (lf 16577454263) (lf 837765196658720814) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573102740) (lf 88520752545806) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136356019618006) (lf 738667307118739468) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 999903581619609750) (lf 6862945485923151052828) (lf 945864781184254022) (lf 999903581619609750)) (node (lf 12819325103) (lf 9150566945342316298294) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 1157540563022135318) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 1044912087552032780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370117) (lf 3490125) (lf 1044916485598543892) (lf 110511187370117)) (node (lf 1400875) (lf 918821193858514974) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8043744299713359953998) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1157552658992398378) (lf 1908841) (lf 1908841))) (node (node (lf 96767761850504) (lf 1135039060579942512) (lf 8560235090792355086362) (lf 96767761850504)) (node (lf 3288702993) (lf 9298140890235679752232) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 1157533965012746248) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 1157560360003092588) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50031738740763) (lf 1134986279391297552) (lf 7453367404769078444074) (lf 50031738740763)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 115459526115342) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 6124994649384040972300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 160532187676709) (lf 9297996768450533867548) (lf 1044950570056351826) (lf 160532187676709)) (node (lf 1564833) (lf 8043708259921224646714) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 882794047985975322) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 765696601867108366) (lf 3424537) (lf 3424537)))) (node (node (node (lf 221199) (lf 3342697) (lf 9076563778673043652630) (lf 221199)) (node (lf 90671650296583557193433100) (lf 981871588641816606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258756) (lf 963886876946251860) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 1157560357318737988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136348821) (lf 6198817656675055681552) (lf 747687706284572708) (lf 117110136348821)) (node (lf 12483739828) (lf 8043618180232095678508) (lf 12483739828) (lf 12483739828)) (node (lf 7583965257) (lf 141296371974152) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 7305541231908302716936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129237069837) (lf 7600842268271616311320) (lf 9076707904856236048426) (lf 51129237069837)) (node (lf 12819325099) (lf 918833288486420532) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 725162013311025172) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 9076536751577721241612) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 30239724216359) (lf 1080949680932519964) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 1107974029354909722) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 91267250044942) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 11074183301) (lf 3522871) (lf 111058459639822) (lf 11074183301)) (node (lf 31338833174565) (lf 9150368773764572102686) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 9150548940839411433544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105561) (lf 1157560355171254308) (lf 2105561) (lf 2105561))) (node (node (lf 112711552966797) (lf 3473785) (lf 1107967979893473302) (lf 112711552966797)) (node (lf 1433647) (lf 8855274917277769089064) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1117012562812010586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441399271468) (lf 1157555959674814538) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782161559) (lf 7600869285471334072336) (lf 909817292467552292) (lf 118209782161559)) (node (lf 31339772698647) (lf 1080958477025542188) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1044923633632083980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 765686711631298568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696838159) (lf 6346391615862070296604) (lf 9076707919149887209540) (lf 34636696838159)) (node (lf 16980091053) (lf 918834387998048310) (lf 16980091053) (lf 16980091053)) (node (lf 104575551798932480008470554) (lf 1157560354097512468) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056881) (lf 7748524300655548481548) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188972293469110281) (lf 3162439) (lf 675621316153491476) (lf 1188972293469110281)) (node (lf 128105521160359) (lf 7600896314765679738910) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211393151111) (lf 954875279644983372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1062977070777794724) (lf 1157555957258895398) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9346855575561) (lf 3539327) (lf 9076563780872066908186) (lf 9346855575561)) (node (lf 131403384971431) (lf 7896134297435675148328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 1157502079175065608) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 1157554862176436328) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 918813497277120528) (lf 7453367402570055188518) (lf 101715094446217)) (node (lf 105015642742935) (lf 9150485876150976970798) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 90170758299662) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 945832893064790028) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 270361) (lf 8043555121041219354652) (lf 108859839381574) (lf 270361)) (node (lf 12819226783) (lf 9298276005921082507318) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157555956185153558) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 9076870017950147264524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 81372048687124) (lf 110512261177481)) (node (lf 129205167055019) (lf 8855364983772758523934) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 963883578411368526) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 141298653626410) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 1044919783730774042) (lf 46731190542357)) (node (lf 7583703057) (lf 1080956278002286632) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 1157540562082611208) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080995317913796782) (lf 1108016361022341230) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 7453376411968333201450) (lf 120409073885339)) (node (lf 12416622761) (lf 981880384734838830) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 129753177489422) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302006923448) (lf 675616917704327180) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517145063557) (lf 7600977378459460927516) (lf 1071972167820623954) (lf 99517145063557)) (node (lf 1548449) (lf 927843786276061242) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 909815645750247450) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 84670582833166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614427) (lf 3285391) (lf 7453376400973216923670) (lf 614427)) (node (lf 97318390292621) (lf 1134993975972691998) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1080980467258097748) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1157536168196784198) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087519273109) (lf 6862900443329807499280) (lf 7748398213060121411620) (lf 954862087519273109)) (node (lf 1523894) (lf 900814491930394668) (lf 1523894) (lf 1523894)) (node (lf 50033618231379) (lf 1157506477490077708) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804336) (lf 738665108095483912) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85837127663781805736230924) (lf 8855256894083166552088) (lf 9076743933653255077930) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 954862085505450036) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1157516373631746068) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 7453232280287582666764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100617059377319) (lf 6862945487022662680606) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 1135009369135480890) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 747687708901818404) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 909820588183601166) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 10134560903) (lf 3408193) (lf 1062964968028782606) (lf 10134560903)) (node (lf 31338833174537) (lf 7600869293167915466782) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 9150566955237920948296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 1157518573862993958) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453732493) (lf 3219847) (lf 9076536759274302636058) (lf 918828892453732493)) (node (lf 25841409253391) (lf 7527172394363048755240) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1135039055949430896) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 111061479931978) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 7379517363785671557136) (lf 9076743930354720194596) (lf 118209782145159)) (node (lf 11437512784544570728470) (lf 810743598894448686) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510330785989) (lf 88520082227212) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 9076707886164538376200) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664234464075638292494) (lf 7526983236581629083676) (lf 945863682075279428) (lf 86441664234464075638292494)) (node (lf 8523341883) (lf 927841587252805686) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 738678859641421846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 891789700221157388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3342663) (lf 7453232284685629177876) (lf 110510650499207)) (node (lf 101716168319113) (lf 9150422816960100646942) (lf 101716168319113) (lf 101716168319113)) (node (lf 7896134315035445444742) (lf 981896877409255500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1157560355305472038) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 107214598553654) (lf 9076680874462378754074) (lf 44531361898505)) (node (lf 8781505959783715651750) (lf 9298086847040151207976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1157507576733286408) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574767) (lf 141302814376040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 9150512881256066826256) (lf 8560199068592405823526) (lf 1269787)) (node (lf 3825655861) (lf 7896134300734210031662) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 93469293232142) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 1107962482066046988) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319065) (lf 6862999529118679597084) (lf 1044946172009840714) (lf 1319065)) (node (lf 499769) (lf 8043681238323460374586) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 88520753365014) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 1044916484389896206) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454313395251101828) (lf 3440993) (lf 693636814174634006) (lf 7379454313395251101828)) (node (lf 128655344124075) (lf 954849990877544478) (lf 128655344124075) (lf 128655344124075)) (node (lf 119310502125765) (lf 981897976920883278) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 1157533969039278148) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321931657349) (lf 8043465042451602014224) (lf 1071941381495046170) (lf 86321931657349)) (node (lf 16174686383) (lf 6862972516317008347180) (lf 16174686383) (lf 16174686383)) (node (lf 130856783569098) (lf 1157554855733985288) (lf 130856783569098) (lf 130856783569098)) (node (lf 1076488969238724782) (lf 141303753916532) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983952629915) (lf 7600770210677578252312) (lf 8781541985277836836906) (lf 981886983952629915)) (node (lf 16711622809) (lf 1116988373556199470) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 10805477390) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 6272586616372495335436) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125906229502117) (lf 927827293601644572) (lf 115456909148242) (lf 125906229502117)) (node (lf 2105529) (lf 9150548933142830039098) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 1044923634571608090) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 909817289648668686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3441009) (lf 8560199059796312801302) (lf 24740957921293)) (node (lf 130303739125925) (lf 8855220874082240544808) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314800843) (lf 9150566962934502342742) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1071965573770756166) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 8855148803294062952464) (lf 765702104391434276) (lf 1237015)) (node (lf 11363716799950966136868) (lf 9150503889449974857772) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 117661972979906) (lf 1157509776025010188) (lf 117661972979906) (lf 117661972979906)) (node (lf 958547) (lf 74774575431688) (lf 958547) (lf 958547))) (node (node (lf 121506572181645) (lf 7896107267041817853976) (lf 1062942978333311018) (lf 121506572181645)) (node (lf 8389107765) (lf 9150666023434607001652) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 1157533965818052628) (lf 14564368537) (lf 14564368537)) (node (lf 140754468831420) (lf 747674512145039372) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 127005875314855) (lf 756691607272882206) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 918844283602698312) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 1157532867380150308) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 1107978974740693006) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 9463472261) (lf 3244331) (lf 909835981346619406) (lf 9463472261)) (node (lf 819750800968704134) (lf 6715398556030482104350) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907571875973) (lf 927851482857455688) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 1157540563961659428) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3178869) (lf 945838393307840534) (lf 95117487743109)) (node (lf 130303739076749) (lf 8043600163634562908200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9298276023513268551766) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1157560357452955718) (lf 1941613) (lf 1941613))) (node (node (lf 1252047979033067543) (lf 9150341744470226436112) (lf 7748524313849688014884) (lf 1252047979033067543)) (node (lf 12685058213) (lf 8855364991469339918380) (lf 12685058213) (lf 12685058213)) (node (lf 46734814781461) (lf 765700456734605324) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 675614719083724808) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 954846692342661144) (lf 1107978974741299242) (lf 1302559)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1157552657516003348) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 9076563773175485513740) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 127551536955406) (lf 13356032135)) (node (lf 97318121824421) (lf 7896026205547059920926) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 1135017065716875336) (lf 118211393167559) (lf 118211393167559)) (node (lf 128658297356482) (lf 1157536166049300518) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 43432789811215) (lf 3473789) (lf 9076545766473557393434) (lf 43432789811215)) (node (lf 61027123585063) (lf 8855337967672552390696) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793800333) (lf 141300800765985) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 115459526393938) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419851398) (lf 7600959357463881646096) (lf 90168141709348) (lf 963870386419851398)) (node (lf 135802102669479) (lf 7600896323561772761134) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 141296640409612) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826975031351) (lf 1044909888528777224) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999887088878043286) (lf 8855148809891132719132) (lf 9076707920249398837318) (lf 999887088878043286)) (node (lf 8523341871) (lf 9298122883533751631926) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 1157533965952270358) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 945832895347048460) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454789) (lf 3539273) (lf 945837293393559572) (lf 92918464454789)) (node (lf 8560118009301034123428) (lf 9150485867354883948574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 1117004866230616140) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1157536166317735978) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849055752) (lf 981897981551394894) (lf 891797396802551834) (lf 82209907429036952849055752)) (node (lf 3288719405) (lf 963862687690440744) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 1157516372826439688) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 1157555961956515948) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50031738724379) (lf 9298140877041540218896) (lf 945847188998209574) (lf 50031738724379)) (node (lf 3825541145) (lf 927837189206294574) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 141300532297742) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 8707529812508821061644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681447624741) (lf 8043618171436002656284) (lf 1107996566927343690) (lf 1315079681447624741)) (node (lf 1564861) (lf 8855355991966666555450) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1157516374034399258) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 909809593067159566) (lf 3326231) (lf 3326231)))) (node (node (node (lf 221197) (lf 3178857) (lf 7748398205363540017174) (lf 221197)) (node (lf 59926672416805) (lf 8855419026968287068190) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 1117005965742243918) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1157555959272161348) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136316053) (lf 7600761199080276983824) (lf 1107970178916728858) (lf 117110136316053)) (node (lf 16174686377) (lf 819749698637578284) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1107974028146950152) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 5534653800828964536328) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 33537051025429) (lf 6715371531134182948888) (lf 8560199070791429079082) (lf 33537051025429)) (node (lf 12685107371) (lf 7527172400960118521908) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 10805526542) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 9076491715581447454732) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026919682362613892) (lf 9150566931048665137180) (lf 135248118464628) (lf 1026919682362613892)) (node (lf 1614019) (lf 9298140900131284402234) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 1157555956453589018) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1107975676205760526) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 10000375941) (lf 3391797) (lf 945866977925742606) (lf 10000375941)) (node (lf 1035927981531652230) (lf 7895990176750040891422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 954873080621727816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810649) (lf 1157555957124677668) (lf 1810649) (lf 1810649))) (node (node (lf 95118293049477) (lf 3408249) (lf 1071939182874443798) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 7379535391378320605224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625468997) (lf 9298239996915272777818) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 1157552661139882058) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 8855220860888101011472) (lf 891802894360690724) (lf 118208171548823)) (node (lf 103915996881045) (lf 8043744281021662281772) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045589) (lf 891801246301208588) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 747672312719130632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870927) (lf 1080947481909264408) (lf 7748524331441874059332) (lf 34636696870927)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1157555956050935828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 882782500563746828) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 135247850012686) (lf 40133852274697)) (node (lf 97318121824393) (lf 819742002056183838) (lf 97318121824393) (lf 97318121824393)) (node (lf 118210990497927) (lf 9298086866831360507980) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1157552658723962918) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301985295) (lf 3383707) (lf 8560054946807259938842) (lf 5301985295)) (node (lf 131403519221931) (lf 8855355982071061905448) (lf 131403519221931) (lf 131403519221931)) (node (lf 990904631520952460) (lf 17247928353) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 115459526443090) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84628054252200188107210760) (lf 9298059812248247402512) (lf 7748398214159633039398) (lf 84628054252200188107210760)) (node (lf 12282290327) (lf 7600959373956556062766) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 141297310679054) (lf 1761367) (lf 1761367)) (node (lf 136356019617974) (lf 747674506507698188) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 9076743949046417866822) (lf 1318945)) (node (lf 12819325087) (lf 981884782781349942) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 1157552657650221078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 1062926485658894348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261111941) (lf 3391829) (lf 1071938082960162836) (lf 110512261111941)) (node (lf 1342104577880981547) (lf 7822347315643144585246) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120453641) (lf 8855401038958056620110) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 1157554858015686698) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 792721505079361672) (lf 131954482593904) (lf 945840591928442906) (lf 792721505079361672)) (node (lf 7583703085) (lf 981877086199955496) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 909815644542287880) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407411798191) (lf 129753177604204) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6107389979) (lf 5829873772398985314328) (lf 882798993238163498) (lf 6107389979)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 141301337702414) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 7231799293808627335180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517413531813) (lf 837755301054070812) (lf 1044950570459005010) (lf 99517413531813)) (node (lf 2105535) (lf 8855364999165921312826) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1157532866709061658) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 945840589646282766) (lf 3473689) (lf 3473689)))) (node (node (node (lf 352271) (lf 3244397) (lf 765694408212693014) (lf 352271)) (node (lf 90673421238059478307651596) (lf 9298239963929923944478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 9150566961834990714964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150666052579048063144) (lf 107762945048644) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136283269) (lf 6420178585559972954128) (lf 7231889378995314442276) (lf 117110136283269)) (node (lf 12483739828) (lf 8855274919476792344620) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 88520081391628) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074417) (lf 7748263089678137262088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85835946946058649289785356) (lf 7895990173451506008088) (lf 909820591405088810) (lf 85835946946058649289785356)) (node (lf 12819325083) (lf 9298086853637220974644) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 1157507577538592788) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 738667312890281996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631296618535) (lf 1116978477951549468) (lf 161631296618535) (lf 161631296618535)) (node (lf 1613893) (lf 1080966173606936634) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157560354500165658) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 91267652698126) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 13221666949) (lf 3359035) (lf 1107996566926999566) (lf 13221666949)) (node (lf 22542605918217) (lf 9297942726354516951070) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9298122893429356281928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777825) (lf 90170759004196) (lf 1777825) (lf 1777825))) (node (node (lf 774704907479523460) (lf 3506553) (lf 6272631660065350516762) (lf 774704907479523460)) (node (lf 26941189316623) (lf 9150422822457658785832) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1135026961321525338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 111061479882826) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488007) (lf 7822230214356251344912) (lf 9076707901557701165092) (lf 100615985488007)) (node (lf 34638307581975) (lf 1116987274044571692) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 1157552656979132428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936103172250435636) (lf 7453367386077380771848) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 52228882882575) (lf 6420178592157042720796) (lf 909834885056249924) (lf 52228882882575)) (node (lf 1564735) (lf 7896134305132256542774) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 88520619147284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 8707754992490189996044) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962057) (lf 3211591) (lf 693635714260353044) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 7822257243650597011486) (lf 128104447402121) (lf 128104447402121)) (node (lf 127007486173319) (lf 8855401037858544992332) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040927463) (lf 91270270582822) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 878304192388087836) (lf 765696607235948570) (lf 26939175854093)) (node (lf 131404458746027) (lf 8043708250025619996712) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523139655) (lf 88519812956168) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007367613317292) (lf 1071984265468428392) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822190145161576596) (lf 7822347307946563190800) (lf 8560172046994641551398) (lf 7969822190145161576596)) (node (lf 135802505322663) (lf 900815591442022446) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 141298250317838) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 1044912086343335948) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 9297933718055750565916) (lf 945866980207509578) (lf 270353)) (node (lf 516157) (lf 1116992771602710582) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 88520753315862) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 1107962482066882572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 1107966880381845524) (lf 110512261243017)) (node (lf 102266259734699) (lf 9150512888952648220702) (lf 102266259734699) (lf 102266259734699)) (node (lf 99135754527527676485877828) (lf 8855419053356566134862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 1157560355573907498) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 9076843004048964386842) (lf 46732801155093)) (node (lf 11879702701) (lf 9298275998224501112872) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770998051014) (lf 1044923633363648520) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1157560360137310318) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120409073901723) (lf 6198817661073102192664) (lf 7748524317148222898218) (lf 120409073901723)) (node (lf 12416622745) (lf 9150666020136072118318) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 141303082745870) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058409375531192) (lf 675616918106980364) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 125906229469349) (lf 8043699236229295472668) (lf 9076870056433054236754) (lf 125906229469349)) (node (lf 2105533) (lf 8043735281518988918842) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 1157536165243994138) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 765702099425329166) (lf 3440925) (lf 3440925)))) (node (node (node (lf 614443) (lf 3309935) (lf 7748524306153106620438) (lf 614443)) (node (lf 130304007577771) (lf 7379481348182792060968) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033081294923) (lf 1117009264277127252) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 1157540566243360838) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954862087250813060) (lf 7379409277394614468624) (lf 8560054952304818077732) (lf 954862087250813060)) (node (lf 1482805) (lf 7600977387255553949740) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 725162012774154252) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586608) (lf 765686706262360072) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 86322065875085) (lf 9150404799263056248856) (lf 945849388424118314) (lf 86322065875085)) (node (lf 4094124061) (lf 8043744285419708792884) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 882794047583322132) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 7748380185467472363532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 96218610196615) (lf 7895963155152276619294) (lf 96218610196615) (lf 96218610196615)) (node (lf 178125984563269) (lf 8855355999663247949896) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 1157516374705487908) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 945849385739436046) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11208302727) (lf 3440961) (lf 115456506216462) (lf 11208302727)) (node (lf 57727112241161) (lf 7822230222052832739358) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 9298239987019668127816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 882796797234806822) (lf 1876163) (lf 1876163))) (node (node (lf 918828892453707908) (lf 3375485) (lf 738675009471676442) (lf 918828892453707908)) (node (lf 61026049810471) (lf 7600959370658021179432) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1135043453995942008) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 141300801159242) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003801809030) (lf 7896026197850478526480) (lf 945846089889234980) (lf 819742003801809030)) (node (lf 12416639143) (lf 7600878309163263246382) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785941) (lf 141296640360460) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511255) (lf 909801899707416584) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798358) (lf 7600770212876601507868) (lf 107760327753796) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 954863185017077814) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 1157515274254319638) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 909804098328018956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3408201) (lf 765693308701065236) (lf 92919001325703)) (node (lf 128105521160357) (lf 9297996769550045495326) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 141298385240102) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 981891933633462330) (lf 7453376403172240179226) (lf 44531361882121)) (node (lf 1071953480082866342) (lf 927833890671411240) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232104534087) (lf 725164211529007112) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 1108013062487457896) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080612379) (lf 9298086833846011674640) (lf 8781559997477323096102) (lf 2080612379)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 141298653020174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077785) (lf 76974001340428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319057) (lf 6863008536317934354460) (lf 1044946172412493898) (lf 1319057)) (node (lf 499761) (lf 8855337977568157040698) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 141297311498262) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 81371645247502) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7379454317793297612932) (lf 3473761) (lf 7453232285785140805654) (lf 7379454317793297612932)) (node (lf 1417261) (lf 8043744273325080887326) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 9150666037728258162766) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1157536168062566468) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339658901) (lf 684626316653428752) (lf 9076870025646728658970) (lf 99516339658901)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 130856783569094) (lf 1071945231127920648) (lf 130856783569094) (lf 130856783569094)) (node (lf 1974385) (lf 10805526644) (lf 1974385) (lf 1974385))) (node (node (lf 119859250954395) (lf 8043492068447412797464) (lf 891806192492920874) (lf 119859250954395)) (node (lf 1531963) (lf 1135002772065714222) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 17247928334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 7748326142271943819276) (lf 8389615707) (lf 8389615707))) (node (node (lf 125906229436549) (lf 954848891365916700) (lf 1108000965242306642) (lf 125906229436549)) (node (lf 1450145) (lf 9298122885732774887482) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 1157552657918656538) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 945846087204503566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 909809595886157846) (lf 42333143965709)) (node (lf 103915460059277) (lf 9150368779262130241576) (lf 103915460059277) (lf 103915460059277)) (node (lf 981897982156300482) (lf 9298140915524447191126) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040943819) (lf 1157555959406379078) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 9150296708473952649232) (lf 9076563786369625047076) (lf 30238650343447)) (node (lf 11363716799950966136852) (lf 9298077842039919706156) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119860996235458) (lf 738678858970333196) (lf 119860996235458) (lf 119860996235458)) (node (lf 1007735) (lf 74774978084872) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 900803496814116888) (lf 1062942978735964202) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 9298239976024551850036) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 909815645347594260) (lf 16711885001) (lf 16711885001)) (node (lf 140754468700348) (lf 7305676342096147333132) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 127004935774343) (lf 6862963501421172195358) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840344261) (lf 7896134315027861192776) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 891802896977936420) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 93466675986446) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p40531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f543d187cb026200ac9a6933b019e092c491802d15194d363cc8bb70ade0d2c06881b50f2e2ee44e085c1070604f40b887d50f461f2c098802b07c60f849a6869d26af033404c534d805619f430e879b0f2e18541f083dd0d6e4d34254935588e6092c5c8803315194d4e2e08174a6a3187403c86870f322edc3cd8bb30f2e2ee43c686150c224d440e0828715ce1adc167838104e212a4405852d0f4e2e7c453870f0b721de29a8c3dd07ae0c44178534da6761e643cb879b0d5e1884337866d0e5e4d349a7cedd0dfe3b829a6c799176e1e5c5dc83e307c21c3c3888b9f16c203b404b805501994cee3cc8bb70f2e2ee43cd861107c20f5c14486af0d6e188433d866d095e0ff45cf870f26751b6e7278d1904c2383236cc6db0c421b629a5c79b1766182c1f083cf0d720b0426e8b250d7e2e729a3d3471a3e4d260348e54a68f0f5c30883e3030a270468f8d9102ca37ac9a2c37105e94d0e30a83e307ba04dc00e813aa6830944592533f86e20bb299dce551a3e0f841eb933b1c254cf645e8004a6770a241308ae6a6733a242608edaa66f1e6c3cb86790d594cd6320931ca4bf1854009800708e51ebe44d87ae8ff31fe492f8422a6670f841e7802705754cc61f083cf00460aea997c55126394cb676d932b8df63b4a994c2f903994c9e3818ea4a64b1e6c3cb867d0d590e7e3338756867b0e7c19e83c4a6470b7c0e78244936f4c8c1bc8375136d4c8e4d9838113994c863c985630baa181298fc5630f260d041cf8723078a1d24971881ea63b0fa422152e1a5c205d2973c60b25cd4c6e1e7860b03554c663158418a62f073c18853158c0a1e244568858a627203c18052c18f324b02988c35706a20bc2987c63303cd4c361fe846ea6170b6404b800502b24b6e1d692daa61315e429552eb87ce17ac98092eb0c3211e42bc8418a60f07dc1224d0b9a1634341f2530587fa172c25753038cba198c31346f78f361bda980c5c30b8a106297fc47909b14bf640e83c4a5f70ec417a52f98dc21b12975d2eb0c314bde97b80a9014e282a97bca43014a2cba97ac245049618f410752f387ce105a966d2cd07894bc61d983af05e94bbe0e7824aa53f4a7c39752ed89fe156a975c45d09b14ba61f4842b00094b9e26c84df0cfe1b52972c7ab10c94b8e3d28890a5c318143ea88a310b54b562d892d4a5674acc0b752df9146202296ac5d525a94b761aa834f05e14b6e12881f705754b6633f8626a5af06ec2e9809503054b562b084f50c0a144c42d92d39146213a430c7a910c21812968c38110994b3e1fe852c909b16f4347827109322034431884ca59b206c456c8af11594b2e451880ea593092401384709bfb37f46fd83e4a58f18ac20b52c585660972961c6490c4d4b063358756a51f4a3c40552bf85be0e340e78d0119fe0f9270cc2df071a073c1444e179c2e38641f252bd837a4a8c30a83e4a5770ff429352b982ea0c043eb889310214ade318863309594ad61fe8472a5671f6c1e287a9104535d66b98d7507c94ac60dc81bd12ad386e70d8e1d07c94abe0138004a55b445c37c9114a5570ffc31352a98afa4a8a953c30b01e14a9631786268b0306f42c08138a54706f409c52a1875a0dca0d2c1b9075e069294fc6230c8e1914949529d8c82189a946c38325194a6e34092998c7e189a94bc3eb0d06121294ac3e90a9e1402949c02900094a464578816a5070fb4941443b87d210ea947c8810fb11fd618987f4a51b1e442e083c502ea2074945c8a30fa94a263ca86e9250f0f1443f888110414a1614381e8a507148427f5281914621ea93fc3e708be10ea93ec27b012d1fd61af82f48f871fd443a87c2a4f71e6c3cb8c690d7a318293cc29f055234fa93bc79b0f2e2d7c5ad8689167149d61f083cf0cfe1a0c15e52738c220074002800d24e3001c259526f87c20f5c00c801305252a561f183e1011a032a547c79b0f322a5c547864f1529496692c8420a4db215c41d526b83de49a60e592678fc61fba929c79b0f32494a3d0c7a11065499637c8e82a4c71e843fc52618ff2109492fc7a11079497600581e4a4b71e6c3cc866d0cde1114108842103de496641d88570fed495e0068004a4ab00540024bb18f361e6432986551761494e3298655190549463d087eca48b1e6c3cb9244a49f0fac009849f0831493631c863b1dba14cc74152478f361e5c923524b81de00125ccc6c10d7a2e62924c01d0009491e13e86aea48b12743565243855207ca920c013000948fe26086e1185548f606b8d90a477186c3cd87990c2a18ec23786768fc7226c3f15239807a033291bc6391dad48d63938b5ca4671c9c918c72318cd48be3828c60a45b37f410c8e62a4573104914c705187d489e37c8db8a44b384c10c8ebca4471be47355221913620a290fc6f91da548763cc854f0e59486e37c83191b71486674d92178df23a6290ad20f1ca9484e336866f08d60912908c48907f5483e37c8e56a41b227441b48079116201a905cde71d2a163c75252098f321e5c58d8b430e222d12903c0731ca948167418e9909823b4a901cc5d0d7a315a900c72d23ff0ccc2ad51fd8c4a47ee2a88500a3f301cc72851f7913a1fc28fac79b056a1b528f9ce4d053e3ae28f8c33123df191c39751ed89da0b4c32986e8a3d70f841ee81f5048d47a630a842708d9) (ReplayFast.packedGroup 6 0x248c0db84568dcb0a643cc8bb70f362ecc3cb8bb90f1a337475a846526ba1b9443e87a511224d545ce8b9f0e1e159c3a54b9d8f322edc14c8cdd26aa3ad4232846b1cca39ec2228503173a158c9b9c42326e30fe49b2d22110694d561a4834b151a015c4bc4b9d8532337475a846508d61e6c5d9935d0dca21f43d288910f9a32ac3cc8bb70f2e2ee43c686150c221d2c3a4871126aa14b45b0812f01ce25e2372c79b17661e3430586eb0dca139435c84df17394d7616982d5151a0154491535581fa1c6414c86150c163ad42328e7b0abe14f45d4534b85321e6c5d9879717720ff45ca868919ba11ac75a52bb8c2a18442c5c0d10a59115e27880c685331e645db8797177222f430a861126ba0a6431786291d7a1c3c3888b9f16c214b4077845719b2162c5c8846d175f0084002458b8f2e2ee434382990c5e18543088799176e18a49ae8ebd0e1e2e7c296871116c203b44e085c107061e3430d872f1d821cec39e8ca901a2039c4bc845702621f2c3d188a10eee1f540b887cf0f4e210c3e687a510ba149c3cd8bb309da116430285390b162ea427c8bae88af1e5c5dc8799176e0a64314935d1d7a1c3c5cf871116c218bc30a86110a5a039c4bc863107c20f74015935485334d2c3cc8bb70f361e5c30a86110d5a0a6422b85670ad62e7c95d8b90a6b30b54375445785321e6c3cb934b0d5a4d743438799176e2ee43c686150c22182c9ac80d126ca1c3c3888b9f16c2149c07380ed07de12741fe897913822e440da85c10706115c3d187d5114205c43bb813d0b4e2ebc9b6c591107f164c74644578f362ecc2768799176e0d2c0da878d0c2a182c3e5883f111e04b422b874901fa14f438c855d17514d969ac80d126ba1a1c3cc8bb70f362ecc3cb8bb90f1a0f8c1f09365138206cc2e08383269e1de41e08349069622844548a8d12f21e8c3d4887b0fb61bac0ba84ed09e201e45c8892300ae033a9b2d35901a21e6c3cb934b0d5a1abc9ae86870f322edc5d9878d26ca1d2c4478891112e1e8c3d287a9114221f43e8936d12f206d4098802b25a6248c9b7c2d509e21baa9b6c79717721e3407080df173e2d842dc936986fa1de29b2c34b068a25e406f8b60a6b30a643cd879726961ab4357861107c60f5c9ac936526cf270404a8184a6cb4d743438799176e1e6c5d9879717721e3430a83e307ba17041c18779269e22841e0834906961e8c546897910f604ec375805709da2e429acc799176e1e5c5dc86150c221c3c2958b9ea69f0e0c2e0874b0ef2223c301c8a311410a663cd879726961ab4357935d0d0e1e645db8bb317721e3430883e307ae0a64546834905a6180c068934f26ca1d2c44788910f461e94450887d0dd617f4278877912460e0c0469358a6cb180c068879b0f2e4d2c3568799176e185430885670ad62e7c9678b90a69f1e5c3cc8bb70e0a2ee2301c799176e0a64546834909e61e6c3cb934b0d5a1abc9ae8bb90f1a18541f183dd0a2a2e7c9a7936526ce1d2c3888b610c064da49698923005a25e49b5c0e702754b4e1f183e125a54da63cd879919763364290923b0cdd180e3cd8bb305a61e645db834926ba1a1c3c6802b044a1ff43ff87a50f4e21f43e786eb0c0613b427881311722248c0298978a6cf1e343cb8bb90f322edc9ae84f305322a341a48515269e2e7c3cd8bb305a64d2c3568687117a18542ff85630ad61bac5d48b9110fa0ff43d286270ffa10b4112802b08dd4d963cd8bb305a61e645db83490f2e4d2c35686af26ba1a1c3c683e307c2224444a87a50f4e21f43ff86eb044a13c4015892325a7023406745158e1e159c2dc874b0a2a4b4c447534f85321e6c3cb934b0d5a121c357825f26ba1e645db8bb9173e4d3c6c385211d7a398c3889363a6be0fea9a7cb9f0f322edc243879717721e6c33786390cee11141fe93630e224d3a9b1d3611cd61bec738536187e64d7e419925103994d0693381f0a6771fac3f6c85710610a663cc8bb726be2e442b5879b176613b4108879726961ab424386af04be4d745dc88bd07ba0f5c14c8b61039e0c4431382f501a24d843878b9f0a42039c076897913824cec7058e63038e1e863f687a107f54cee3cb8bb9070617043cc8bb7069606d49a5879b0d5e073c9ae868717661e341ee863d264600ac09887cb0f9a1e8c3d287d510fa05d4375807905964d0499d53619d7a18e49a742998f322edc5c8856b0f362ecc276879726ba1a1c5dc878d07c20f3c38883451d7a1d2c336863d0c6e224471c8ed30f4a21f4375829905862c929afd34b117a4d7c32e8626a6bf22f49a5879726ba1e645db8bb91d7a1c449af8b60a6bb1e6c5d98799176e193c5c88651151a19349a588bd0c2a0bc49af862f26ba11ca9afc79b0f2e0f841ee86af039e092c9aec04326a14d6e3d587d2a6b306144e05351809e00129a5c799176e1e5c5dc8705269536566ca87391b0d4d3633d86210c3a1e6c3cc87970cde19b40e793050d6d4d2e9a6934b26a14d369a3934b8c3a1a1c3cc8bb70f2e2ee43c680d12696070400a934d16c207a4388837d068a1a741808b95102216f43d288a50ef14d36185934b8cf619e433e934d26963b4a9a6c0d10cfa18743cc8bb70f2e2ee41f183e107ba0f5c1e7870f0e222e7c5b080e701da03bc17a897913820dcc0da834b0ade17041c1813d02e2)) (q (ReplayFast.packedGroup 6 0xd2c1658ae7059e1a2c375887d0f4a1f34420819902624c4c22d4199833201e445e89790dca2e441f183e1005600bc067892283331e6c5d986e5172213b43cc8bb70c9e1e5c5dc82cb15ce1a2c3c682cf0dd621fc3d3885f104221f43d287cd10f61e8c40487d505323b2c3888b61070222f44bc834b036a2e742b583dd07ae09c40e0831101a203b4096819913810b2e5ce879b17661e645db86e51722193c14c879717720f8c1f083dd07ae4cf43888b6108ae2e543448eb5151a0c4414980ef01da0b2c04c802b01992a363cd879903ba073c33b42cb85321e6c5d9879717721a2466e8799176e1b945c8864f1d6a16f445e897906962e742b584ed0f1a0f841e78079268e1bac37182cb05a61ae45928a8d046e0b0a9a3c1b50c2a184443d887d0f461e9442487cd093204c4989c3ef0b15115e3cc8bb7117a25e41a581b50dca2e442b5879b176613b4989934700f2025404689c112460b5422b87b50f6e1ee43d187a50f4e1f543e6882110be06640975347a6261e645db879717724cf43888b61117a25e41a5879b17661b945c8864f0ad613b414c861107c20f5c259829307de07040e7845b151a211c16982250f56200a99ec799176e22f44bc834b0f362ecc3728b910c9e15ac27682990f2e2ee43c686111d961d2c3448895172a1e9c421931308b64d1c1f784b2a62722f44bc86e5172200ac01792d3124522f65ce879b17661e645db86e51722193c2b582990f2e2ee43c683e107ae4d749bb88bd01a2039c0708b6113820df41a2874b267a223c14987a303824c4a45ec29926ba2e7445e86150c224dd29bbd35d173a0a643cc8bb70f2e2ee445e86150c221c445b080e726eb14b49378b9ea6bb2e743cd8bb30f322edc3728b910c9e0a643cb8bb90c2a18441f183dd07ae2b9c3458eb51d961c445b080e70a5a0c4409d862b001a4d2e12081e4a68f01e43cd8bb30f322edc3728b910c9e15ac276878d06961d2c44887a5267a06d43db89c10112248c16a80c6a67b01e43cd8bb30f322edc3728b910c9e15ac3cb8bb90f1a4d3c9a58689124602345ca4b9fa68600125cec79b17661e645db86e51722193c3cb8bb9117a2e7c3878b9d255e004c00b9346a55f4b1c75e4b9d8f2e2ee43cc8bb7173e1c3c3cd8bb30dca2e443278299117a185430883dd173a2e5425980791d961a2c573808d0126025449189c126ba0d241a58345151a25e45b08005007e4a8c0119322973b1a241f88e648dcb0a643cc8bb70f362ecc3cb8bb9173a2e5434486e5173e1c3c76546e58f362ecc5ce8b9509d21e5c5dc86890b7a1b9401582990f322edc3c686150c220f8c1eb92af07de4cf4238864d26ea248c16a86eb10f61e8c424849900f201fc4e0818501da2d843888ecaa6eb1b94015936787c60f84066533da55e10149b352af8f362ecc3cb8bb9173a2e5434486e500560a6430a83e307c211bc957937726ea033c68c892300fe4cf407589c0a6eb4dd49bbc6e50056185423792af0f362ecc3cb8bb9173a2e5434482990c220f8c1ee8d8b027614a44bc812b1b6615440925375801e1b94015861508de4d9e99e92af8f362ecc3cb8bb9173a2e5434486e500560a6430583e307c20f741eb83cf004a10bc0d692bd1b662ea4517810112f12e76372802b053222f430a861107c60f841ee83d7079e2e7454692af07fa4c34259852d001e001401280cd257a248c0168978a55f1e6c5d98799176e2e74546865106921b9401582990f2e2ee445e878d0c2a18441f183dd173e1c3c2b385b90e96223c3d1884f255e1a2c57392d3124600b44bc813b2546034428b83ef096611bc0499355804a0012957c79717721e645db8b9f0e1e0a647654b9d85322e7476586e500560a643cc8bb70f2e2ee445e86150c220f8c1f083dd0e1e1c445cf8b6107fa4c3429680ed0966003c0028027019a4c8c04b4b9d8dca00ac14c8799176e1e6c5d98797177222f430a861107ba1a2c9aa8ae725a6248c5ce84b308e611bc03c8093012a19344e0936726961c445b092af26454d9e3cc8bb7117a158c5d4842f00094d2e3cb8bb9070617043cd8bb309e20b540db8799176e1e341f1934aa6bb1e5c5dc83830b821e6c5d984f105aa06dc3cc8bb70f1a0f8c387856726971d2c44788910f461e943ea87b710ba05cc0618605027a064498d8a2e973b1e6c5d9879717721a2c57393550dca00ac3cc8bb70f1a185430883e307ba0f5c1f783fd173e1c3c2b385b9173a19343a5888f0f46213c28b80d1027625e406a9366973b1004372802b117a18541f083dd08e24abc12446e585321e645db879b17661e5c5dc83e107ba1b943268651151a2e7466e824b0d162b9c0e78b610e2233925cec79b17661e645db86e50ca22a3402780432679066607e879717721e3430583e3079e17041c1860502e60f140cc813d035228ba372c2990f362ecc3cb8bb90c221b94345868915ce2e549aa8b9d269612cc03c808d012a248c4e081b705aa17041c184570f6a1e8c3ea92bba57605d29aac79b17661e5c5dc868b15ce1e645db88bd0c2a0f8c1ee834906960d149aa8a8d12f22d84991813b2546038c0118004973b1e645db8b9f0f2e2ee43878ce50f322edc5cf85670f2e2ee4387878d0e9622443d287b70f362ecc3728689172a1a2c57382990c224d7422b84b308d63af222bc079011a) (q (ReplayFast.packedGroup 6 0x7043cc8c470f2e312430a83e307ba2edc49a892313b2027c2e08383039e2db41a292b901a2034c3fd52b983664ae2491c2ab05421e5c624879b188602244914bb785421e5c624879b18862edc0e78922976f1e6c62184f105aa06dc155807903821e64623879718921e3430a83e307ba2db41be83450d6e260409d80d10602203c40887a30f4a1ed440e87d701860f145db935313b12ede1f18177263629340c78dea8d6f1e6462383450f2e31241be82ab002207042b786b70fff1e8c40782fc8d6f1e646238345118a1e34447874b0c9a49dc00242ab83820a843cc8c470f2e31243cd8c430c2a18441f183e107ba0f5c155864d0c9e19445fe8ab30d6e24d43ff81b7176e0a3c0e78b6d06fa4b240c289d9259611c4124813b0c9226048fa80d31b1e1b846c552cb868a00ac02b89810ade034c098830125961f2a964c799188e0d143cb8c4906fa1e6c62186511566193c5fe82a101a20c0440787a30f964b240158057130215bc09852c98c9a18541f083dd08e209243248ecb0dc23b4c8fac68123e949de30a83e107ba010c9644bb78ffe1e6c62182a10f2e3124491cb010d163b2a3ffc799188e1e6c62182ab0c9e2ff43288ab30d6e24d41508797189218441f183d70e221c3c5b68c35039e075458080a113b203b40c246b787c60f8402a80ce85570a843cc8c470f2e31243cd8c430c220f8c1eb892316da0aac0e78bb71602276434581851d9603b43878c3485571e64623879718921c1435b879b0c5a1e643378637188e2acc1a486771672248c5b681c106161e5c62483d70c220f8c0c289d9070617040d9861507ba1ffc49a82ab005600b43fdc13b13010aae3cd8c4309e20b4c3cb8c490f1a0f841e782250ff61ff43d187a511421edc40f887d0ef203141e286e905560b0c93b47ff8f36310c1698799188e1e341f183e1019e00ac029822513021ffc2b787a7268f22543a54bb792462db435b82a10f2e31243cd8c4307c60f840e781d504822c0406780a112692ce6316879b0f3218f4116866e92471e5c6248799188e0d141be871103821e3417e880f10221e8c3d2888f114a1d2c3a285fb0edb1bfc3ba46b78f2e31243cc8c470e0a3af2150c6b705ee248c3cb879b0d66097c3cc8c471892310c30a861107c20f5c5db870f186a0a8414493250c3618a431785270eda1ce43278bfd08da487473693611c291db670593631cc50a863cc8c470f2e31243878c350d6e248c3cd86b318861e341f083cf0382073c13e81dd15661ab499b834905a619449a68e4d19523ae4762876d268e00ac11287fd0f4a207c1e282a105822ce29a3c9230d6e1e6c3cb86b303ba1ab49a68799188e310c0e78ab30ca218541f183e107ba033c66c8935005a4dac4c04bb78d6e248c3cb879b0d661e646238c43176e073c0ee8ab30d5a1944310866f1d791ade49186b70f2e1e6c3598799188e312462183e307c22db43888d1f176e09f4318933703ce30f411580cf19ca24d499ec0b51abd30f67698e5507c20f3c15e8e39053e2ce25dbc7970f361acc12f83e107ae0a2470993250c5218bc75e8e6b0c9e19445d9c3f716c34cec0e4492380f21e5c3cd86b3050e248c0158b9516c21adc4628799188e310c75e864f0ca22ff45598b9d808600125cac799188e1e5c62483dd07ae1c443878b6d186a0c4406880ed01ce27644c081b30b820e0c0ba856f069604c45c8c7d511461f2a491c799188e1e5c6248b910e22248c5b64b918f2e1e6c35982870f32311c62183e107ba2d841258ab30ca23af25b0c7970f361acc14080790d0e310c3c6860b07c20f3c32686290d5a4cdc33d8b6113b2022449a81b705aa13c437588830f521eec06182c109ba2ce40548c3096c31e5c624878d0c22182c1eb83cf036617041c1877911521ea43ed8173027a0dcc2d58bc9028e30f2592c7a710fd248e3cb8c490f32311c3878c3507ba1e6c359828707ae0c4407686b707c60f849ab46b78f2e1e6c35983dd07ae248c00786b7000e2c945b6801106211ade3cc8c470f36310c326864f24be2ff2359c6b70c3a1aca592c799188e0d143cb8c490e221a1c3c6861507c60f74491808f001e276409d934f0ade2602491c6870f32311c3cb8c490f36310c3c686150c220f8c1ee83d71246002c0ed81d1002a2db4559813b030a1c441a28651130227642b7934e92471a1c3cc8c470f2e31243cd8c430c2a0f841eb8289264a18a4317892316da1c4475e864f0ca22ff4559804f08e5248e3cc8c470f2e31243cd8c430f1a18541ee83d70622038c077800901d2260461a847313b215bc1a5870f12462ff2573c007052502860b1825f0d1601f40508d1894471e6c3cc8ebd1c26090433bc6770c3619d24fecccd1996112c66c49c18e96116c44a88811085248e327934e88af03f40cc80ff1246034430583e3079e115c0d6844501a21e6c3cc879707ba0f5c53a8a7114e62974327870f01ae3b2c6728ebd144618a433b82410621248e3cd860b07c60f3c27688bd835a29c222bc6150c2214b41f3879b0c160f8c1f083cf08ae06b453882d305aa27f448180cd0196001c01d800488af0fbc30583e3079e06b43cd87990f1a29c4539864f08b61bac420889310f90b2e00c8299801a092a0ccc79b0f321e5c3c686150c222ee45d98bb70dca2e44276856b0c9e2e7445e8979036a) (ReplayFast.packedGroup 6 0xf841ee824508de18f433642ab85860972023c047118a1e64623800505560d245e48ab285571e6c621879718921dcc3458b0101422764044893509e20b540db82ab02ee034403c86b70c9a1e64623878d0c160f8c1e78cab186a159c38782ff0e9637ac5b68891112e037c3d287a913021edc3e8812d018603f40c481a914992766023879b118a001405086b70f320f8c1f08099194248e433b42ab93b20aac3cb8c49008e23143cc8c470c2a18441ee83d706222e7c2958b6d130230d45fec7112479276615582a10f36310c3cb8c490ee61a2c58083d707c20a2c02386b70c9a23143cc8c470f1a18441f183dd000a2ff431584190a424d0c188898116da0bcc2b7834b06e20bfc0c080d313b12ff6023879b118a001405086b70f32311c30a861107c60f8466e8ab30cee0d245fe8c350a5a32ac91c80989957034435b864d0f32311c3cb8c490f1a32aa66ec0470f2e3124462800501421adc3268799188e1e3430a861117922ff461a852d01a2328404c8cab81c203b44c08b6d0ade0bfa650c3e307c200ec06642ff8e220df417f8c3d8e96203c451888e97fb011c15587971892231400284f30d6e19343cc8c470f1a0f741eb851501a24d0c188898101ae2db25e4c799188e18541ee834b068226040cc803f02224a8a5cac46b0829248e1fd87ffa676072a3fdc79b0f3218f411b866e8ee71dcc02387fe8ee7248c3fd80230ee51fee1508cdd055638341f083dd0ff51dce35b864d0f36310c1f083e3019a24d416a878d09e21bac43f87a710be208443e87a511220a846ab8cab0f32311c3cb8c490c160f741eb83cf1b664af40d68981149a15bc1a58197032a1d2c30287730789248e050807905560a840158b951d95028602386b70c9a0aac15088c50f2e31243cd8c430f1a184430583e307c20f5c1e7829316020b3c34583810db632ac1268085126a028427889d90dd6060c43c8883027a00143d687a9102e1eec491802b003a03146d981ad06e229345e4819506c5248e15582a10f36310c3cb8c4907ae0f841498b010d16021449a8d19124633723fdc2451c62085c559408587c20f8c06540478d6e0aac150879718921e6c62187990c220f8c1f083d7010a1fec1498b010d16346466e8009030a276403e8935008e012433b47fb810a1adc32682ab05421e64623879718921e6c621878d0c2a0f8c1ee8079000e003c5ca8cdd194204ec3458981160215bc1a580870e9624d444c82d509e2031c0e1c7ab0f79021615582a10f2e31243cd8c430c2a0f8c1ee83d700562ff4007813b1302070c49a8087010a2c044ec868b1b16034c1888b6c83871e6462383e307ba00ac30a8bfd001e04ec4c0834b0ade004c03c86b703861934150879718921e6c62182d509e200bc3fd8b01011e276461e8b6d0e22034c6c84c3d87ae0aac1ee83108ff71e3434587fb0dd6399443e83f70f4a20c4448879f0e961fac38881ca97fb00ac1f082ab05421e5c624879b18860f8c1eb8293019e2c0449a868b1a32248e05a8d56838700ac15582a10f2e31243cd8c430c2a0f8c1f083dd07ae248c14980cf160224d4345802d1c1a34644c081c300fa04ec5b680e913b1248e3cc8c47069200ac35b864d05561e5c624879b18861e3430a83e307ba0f5c007813b130215bc01689350622021c0428b6d16022764388868b269d1ade15582a10f32311c3cd8c4307c20f5c35b829312462acc3288c3d24be001c0438bfd19b200c449a4c3d8f32311c3cd8c4312462acc32882ab1c1623140028c3d003a008c66c9281842e38ba61ec79718920f5c15083e105561adc14592810f32311c3cd8c4312462acc32888c5000a30f46ef837117920de45cf89810ade361c1a4824d052601e43c6860b07c60f3c6d781ad025629345ca839b0e960d8c948888c987b0aac3cc8c470f36310c4918ab30ca2382c30583e3079e30f2940c2ab0f32311c3cd8c4312462acc3288e0b05421adc1eb83e10526231430583e3079e003c00292b3187b04f49408e2f042e336400e8c3ca5670aac15086b7118a0f5c1f08293001e00140688799188e1e6c62189231566194465482d3069201e4145879718921e3430583e3079e377c0bb837113b22f240ac838325660e640cc811703594a063cc8c470f36310c4918ab30ca2377c30583e3079e008c61ecdaf0352354c0c48a4c976f00b466c492385560f8435b83dd0496091c00f82a107ae0f841558293000e1ffe46280048d6f0aac15088c50f32311c3cb8c490f36310c1f083dd16021a2c75a864f0ca22ff4559927726a2092a155c2a10f32311c3cb8c490f36310c15580110d6e2acc32887ff16020794345862d1d691ffe3cc8c470f2e312438287ff03ba0aac13d8799188e1e6c62186b71566194475e8b390cde18dc61e47ff8f32311c3cd8c430d6e2acc32882ab00221e5c6248b6d03ce1c443168ebc8d6f0aac03c81c10f32311c3cb8c490f36310c3c686b717fa15ac276864f0ff62c040e78b6d0e220df41a2874b0ffe223a3fdc2cf0d160e0413886eb2502202235bc2ab00f207043cb8c490f36310c3fd802b00aa24d40db82d509e2031c3da87a310121adc5b681cf16021a2c1c082708d6f1fec02b89810f32311c3cb8c490e221ada3fdc2ab00221e64623879718920f8c1f087fb0e222db40e780cd01351fee155801100f2)))) (q (q (ReplayFast.packedGroup 6 0x144c0a98ce51d7a357c73584550f5624c412481ff03ee008c97381ad25ed144e1f083e3019a067c30a846f01ba159c3878b9d0a0603443c683dd0d52144c52692a3022604440cc83410a2a09242b080df0f5639e47318cd9269e11344e947ab8f361eac3278d8a8f571e6c6558c208ac30f741f082490c2a11bc00081e719ca3af47358e831c72384c10b844b155914562b3870f0f361e643c683dd0c9a19b433b8515249a4c8c17f8b788a27185423780010f361e6407b85130cee2a3435b45138c2a11bc62384f5118a276449881a1155913d61f083dd25dd06863288bb682a71e6c3cc87970c5219b431086ae81bb067c5ce85b90a061e6c3cc8c9b0ac203744c8856909ea000407987ab02a601e42528095011605dc58b894b059e1e643c6860b07c64c6c26c8a7318ce179405386050186165442f41538f561e64468878d0c220f8c1f083d7095e060c33d813d0fba032c2428c671296054c0aa8a7317e61794053839b0c0a068428988588fbb1e643cd8c9b0f1a182c1f183cf08f23254042894b05aa137c35c86e710fe1e9c42f86050baa176c6448a73023206b23d5c7990f36326c1f183e109e24dd44a584a5019513d627a80090f32234400245d78c0a16263e6889310b913d63cc89910f362e743cb86150c220f8c1f0846f126a30942c484af019e19ec4a5802f13fa18a435786b719ca2a3427a45898f3223442b2c00f000903762b0879911a2067c5ce85b901a203744f783830b121c545c180e30aca00122cac7a70f7115963cc89ef0f36326c3c6861507c20f741eb83cf021629cc3d5846f257a3094089856509da32242f092e100f2175c2ca47ab8f32042c53989ef0c161f7c63384d908f212940ad85948217182c1f183cf021606b22ebc611095e1e640c3887902b611e463345958c2212bc23a87990bae29cc43c8c6708f232540a185db1b9e05c428287dd0b2a1eac42a48798f3218541f183e107ba0f5c1e787df08de033c95e8c251296044c0538c89083a351a3efc7990f36326c01c8041007e252c6128ad90cee029c3298d528baf182c1f183cf021606a22c4c799033e037446885030bae038c2c445d78f3218547358e8301f200242378ce5089a309206ec79911a2037406f8b830e2a16260028e831cd618542c4804108dd16263cd8799184a11342258ce51d7a00fc33b45618f3206cc0da89ef1322037c65784f58e2a2e0a0cfcb9d0a061e641f183e107ce005c31784a9082e4d4c0cf81b5036e26444a58053019d067e3cc9353002e0f9c281862f082e2e74254861507ba13d42fb85ff0ac215a464489910b1204f40cf92a3008200120cfc7990f36326c3c6861507c60f8407e8133022a043c0678471033229cc4a5864d0742067a2c4d3530f3213d42b08c890ad226442ff85f7002e0f9c281862f082e2e74254849d0c22182c1f183d7030627bc2d587990c2a182c64a92ed0f321e6c64d878d0c2a0f8c1f080fd0266045408780cf08e20664539894b0c9a0e840a1819f85aa1bac0cf88790a2722bc3ef44f5a6a62e7424e83ef0b7203443c6937709ea144c9ba86048a272e741f383ef002e12749a985030c5e105c254861107c60f5c2fc85890306144a2c4c7990c16162464a85d714e617949b545d78c2a0f740a9800501e6010408592a28b131e6430585d726d5144e3cc86110c16144c2d58c948a27140c06887990f1a182c1f183cf25aa176c6448a730352043c07944f58b7203443cc878d0c2a1844305885910b621743d687a30f4a1f7c3ea884f11421f3428b85130eee1c542798b830b4a32543b185910b1a13d42c48bf302e2375c64489ef02a2156c06f8a7301fa26440cf83b902594dde3cc85b90f1a185430583d7076e0e0c1bc838113de2fcc58b92d7027a05540a88c9514e6176c9ba860525aa216442d8c890f5a1e8c3ef884f033e144c07e84f30ab54dd63cc879b1936182c272936b89b2319a9a9cb9d095212743878e99259701ac68f4b9d8a062e741f3934c973b4d4c023861507c20f745ce861f0c6218a423692cb0e1e39ac75e83f10ca22ab4123824b003e4d760048004a5974b2c9abc70b1cd52e763cb879b0d66011c3cc860b0d5a4cdc99286210c4a19ec26b93570e1e1c546338b83173a4b2c72e8e670982397a5cec79b0f321854337866d1c3211bc0038b9ca6af182c26b86151d0639ac7698e551d320fc42608c0708da11bc3fd8e39053e496a9a9c0470a061e6c3cc861507c20f3c4678c9b0e1e4d3473583f1184211b423786290ff64cdc9928e391da6395415e829f16b54d36317933b802e106298cc01726314b2e3cc861507de0fc42368c24a59304c45c88174a5671e642ab872c930327f422a8980960339ec75185331d991dce3cd87970ee62c0464e523d838a399699d83f89c1b033c4a44d8b8caa2b5266ece6d09123a6a655c6511559311e30a84730f361e644c7899113b225fa621c03119b130d64c8872313192f263cc8797193e1c8c6454b6d8c0a1d2c971885c96031a3458c4ab38f2e1e6c64e83e307c20f5c0678293129a2c64040868d1a311dce3cd8772949b0f841ee83d7079e007c01192bc93b3193c4fe8e631303113473c49358f361e6430a846f0cee30944c88ad9006627f2462c79b0f3219dc64d898f15aa308432a803319b11dce344868f16291ade3cd87990c2a) (q (ReplayFast.packedGroup 6 0x1d1c09882fb912e0b3e43187d08543112c73685331cc107e625f81f9089647cc71741f99c4a390c14f8e7e82a703443cd87990f2e1e3430a83e107ba0f3c0fc846f05421934314866d0cee054c31086230c6e18f431c86b704fa1ab499181c1002a0af496982cf05fe326c4a58b8316ba13b40db82d506fa1bac43d887f0f461e9c4078821067a066419d82fb0686264419cc11100090bfe30a846f0c6e18f416783cf07c20af419c856b05fe2c7425f844d198e338414f8cc8897f3904733829f1c410f0e672844d1cd50bfe326878d068a0bfa167c3cf07c20af43cc8c2516d62cdc3888e551c720a7c76942a18c2a07e423780dd0f361e641f183e1033e30846128c0f05423af43888b6b01ce311c1678aad0342033449842cf83f2067c30a846f0f3230941508ebd0e222dac3cd879707c20f7412584f50c620b3c35742a183f21854237819f0f3230943cd879707c20f743d5824b0c620a8416786ad0d5e4b4c27a828712622dac388933d1a3d0b3e06e861503f211bc6078799184a182c33c867b09ae301c1678b6b0e224812167c1c10f36308406887970c2203b40e789d30d662bd40d985c1070612bc167807904e24a3c2b042a18f323094672871106162daa0fcc79b0f32185430583e307c20f741f380170c5e0a842388415093a12a406781f9193630944a582c715b209241e184bf199a17ec67086790c86136436945fb8f32182c35c85fb09ae319a25fc799005e2644526800487870f843cc83e3019e252c66c8d17016a354a163c653188507e6317801707ce18541508471082a127430584d907c20f8c1f3862f002e18541508471082a12a406784170a421e6c30583dd03f219e4369863f0c86156412487ab1cf233647508ec10a6630644a28031158d07e6150861508e218bc00b83e7082e0f841f184150952033c1e1849d0f361e641ee82c70492124c3a18c21126206dc16a84bf0d7e2cdc0fc81f50e7e130474187390e5e3a1a39fc7991d321ce43978e9a897f1e6c61084e50f1a3b4c73f8e950dce1c4439f84bf10fe2dac3d380ed10be274c3cec5c10c091d0e3cd864f12921d0c22985fb19c11d0e3cd8e83199a1c440178b8101ce263a2fdc45309823342249ce791d1e130475c43c38f36301c63189410c9e336475e802f0e22260c0738b70858f185423887ab1cf233647478eb90982301c55f803112810a86317801707ce1e6c3cc86150c160f841ee83cf05421054963866d0cee054c24e85210c4218dc31e863909ae09149918559248e0af416383390786124c2fd86bf1842107464245fb98aa2dc4388924d1d51124e7698ea51dae1c442998b7887872cdc5a3841d16a10ce61e783e1057a3a0c73f8e251c861c4414f8b1c858f1e6c3cc8c9b184a319c6448b5d083a1afc73f42a18c5e03743cd87990f2e1854308860b054231dc9868521008e1ab499b867b09ae16946338c9508ee39d474a84cd1a950a8632680dd0f361e3430a83e307c20f741638339054212a498680cf18ea31b44a181b709e20b54375887b10fa21fc3d187a50f4e22843e6889110420f0c5ba84930e8617ec1a58341130e066408a92a28bf703443c686150c161d2438c855f01fa04b42fd89868e871e3430a83dd0ade1d0c4c392a30bf7037c087811513be29740cc838307420f12249c78d07862dd42fd8779077a0e0c3a589df0ade124a2fdc78d0bf617043a589df0696124e06f898687871c441a285150bf61d2a19cc64d0c5e0fbc1f3879b0f321e5c308860b07c60f841eb84870d664c643569337264a1484310867b09ae19bc2d284e109261e8c43d83c30672033c1448e1916721e743888e831d3239547698e39053e130492d479d8f361e3448d935917010ce63cb879b090e1acc2de80d10f321e3430a860b07c20f7403c82870932091442587a70fb2229c28a85610f3a156c2ac83390e5d1e765bc80ed13c515861c181748787182c26b879b0f1a0f0c6528ca7195a1bac2608c62858f0374326862f002e0fbc1f3879b0f321e5c30a86110c1615849868521008e1acc3569337264a16f4310867b09ae19bc2d284e109261e8c42d887b058e328400242c78ac61e6c3c682c70bba18140db83c30dd62522163cc5d128206dc163449389c216f43c68849114214543ce8499092601e423b8e1916e113863cd84e909c2318a3cec79b19222dec2748e1900f212622b0c52f07ce1e6c3c686110c160f8c1f08c75269a127425480cf128606dc27882d50dd621fc3d3885f058e31c427e85a48a2b1c449b44513868a1d2a163c5b52641067e4c089fd1cba114c73140dd833e03743878513058e1854237879b07c20f746728e6b1d06113461085150ac22ab412586290d6d15863cd87990422194433b8ebc8a2b230c92a42c78a260374387819f173a185400482c708da3af47358e830896230c00242c78c5200242438e6b1d060b1c3118004858f1fec71c8caf0c9a1e6c3cc866d0cde111410882411c260fdc41488310f3a1e7c3f788350fd607c40f7842303960724163837d263d144e06e870f033e140c3cd87990a26007400f85150c521f7431c85610cd91f7671c8db907ba0f3c19d8edd063206622b0c0430cdd145630a846d0a2a1eac75e4515803e00041f083dd007e091c18580f68a270374387819f0f36185430583e307c20f741e7846f019a) (ReplayFast.packedGroup 6 0x21e43cd89490f32326c060898f0ade06d403c8797193a1e3463188a716b61b6405482c91ab6351c06184c909821ee46a587a7093e217c02385bd0c09229e3cd83e1079e07dc15d82c310fb1a04369442f80021e6c3cc860b07c60f841ee83cf004a009c0d68249048a29c431d862d085e19b464292e90202318c0538d2e90f31e6c4a480010182263c0da807915aa00b41688879118a21f43d287b7018e139c63192e9021521f6168802d0f321e6c64d834b0ade06d43c686150f9a1ff4448812f01fa21ec238864d04461d240f5871905fd21ee000879b0c160f8c1e792e918c632e40d680a714e121e63cd894915aa0b44060898f005a037404480010f32326c1a5856f036a01e43cb8c9d0f1a1854308860b07c60f5c1e7801d0042007c03181ad14e221e406387b70f4a1f34448812f05fe040407f8719190a06643a487470ab61934387871108da31d45c083fd09f20bac04c8161030121e63cd80c1131e1e6430a86110c160f741eb84eb09ce011c63184d909be127c23686370cde18b439fc3110a5a2e0406b8c7481bb1e6c4a4808900021e6464d80c1131e0d2c2b781b50f1a185430580dd0e7e13ac27384ef008e318c61092e910f62b54016813119761f4400e801f0f5213646b78897093e0bfc43c846c90f700043cd92e901121e5c64e879919361854021930d18ea1c3c6c840dd81121e643cd8c9b0182263c1a5856f036a1e341f083dd079e0b2416882cd16b62b5458a81f701ba04c465d87d1003a00843d482bb1ade225c13d82ff048e21e638c864d0e911cfe3cd8949011200043cc8c9b0182263c1a5856f00f21e5c64e86150c221d0c0178c2101ba026c6c8870f259e31d206ec02b07ba0f843cd802d15aa1cfc12281c1005e308493b864d0f32326c1a5856f0f2e32743c680dd26462e043888c3d06011cfe3cd860b07c60f3c01181f71a5606b45ad80a514e103763cb879b193a18441f183dd07ae0e0c1be837913da2e045f78181264605440fb8a711a5602945ad40898f321e6c64d80c1131e0d2c2b780790f2e327446783dd07ae034406e83bf07060df41c089ed17022c540bb80ed25ae0224023894909d61d0c015802f005a308456a92772646073c98c8663004e1ada06ec0d10f321e6c64d80c1131e0d2c2b780790f2e32743c683e301ba17f42e085b90b7a27b463a804702ee03b404a808b17022c544a48711059a4c6c538873f0e9619343a1802f005a308493b8ad48e8706d409880c70f9a224c3db473f836a224444b87a50f521edc40f87d101860f140ca812c8bf731d40768b8085ff1e6c30a860b07ba0f3c2af833b190a040c0cc40dd8bf603443cc879b193603044c7856f036a01e43c686150c22182c1f183cf035a29c439f874310f20404642842f09b2156c2af8c630e32037417f84f90a423244256804708ee13847488d4b25c21dcc05389ed0112252217fc00101821e5c3cd8c9d0f32326c63a80f30e1e05dc6f581891abd037606887990f36326c060898f069615bc0da80790f2e32743c6868702a6037401582ff18e921562c98c908e871e6c30585fb079e0f8c0d68a710182263c3a18c85020221e23a1c60b0c2a1e6c060898f079e0f8c0d68a71085e157c38c855b10f61294068879919360d2c2b781b500f21e5c64e88cf0f1a21e407f81990e861cac27f887d25ce0804014802b05ff04c417f87cb0e22215243ec7970f36327446783e1079e318c24292970cfe0b045ad80b11abe355c3b58d6a885f1e6c1f183e1086a00842178c63019a30844a4802f014e32e243dc79b0c160f3c1f181ad14e203044c788cf0f320f841ee88790202321443d847f09021d0c30e86210042009c21788c50cda092243dc79b119e182c21a874309be19fc241487981a21e643cd8c9b0182263c1a5856f036a01e43cb8c9d1b7204b438787110f9631d442acb810f4603b43ea856113d91d0e3cd860b079e0f8c0d68a710f2e32743cc8c9b0c2a156c27c85a318ea1c3c6f58d5f031236e239fc79b0c160f3c1f181ad14e21e5c64e8799193618542ed85e50bc232446318c85086a156c26c84f90b4631d43878deb0322357a2fdc0d10f321e6c64d80c1131e0d2c2b781b500f21e5c64e878d0c2a182c1f183e107ba03f4011801d004a04b406687cb0f9a25243d187a50faa212440f885d0ac227b40bb931b14e2042c30285db0bca17846488c63190a136426f8479023a11d40238199092a0e841f783c508de0b2461088c516b6067c12286d10c5a19b2085c79b07c20f8c06689490c2a182c27384ef09d6318c610804709b2127c23740c180f21e5c3cd8c9d0f32326c3c683e307c217ec3a193430216007408881130e7e034453881990e62321406689ed03620d041d085630bc21c8c4a485c107064a3497080c119d11d0e3a1879b0fbf233c00247dd8f2e1e6c64e879919361c3c3888c7501ce2e023cfc2a31c691d0e30a83e307ba003c003813a8e7f1e5c3cd8c9d0f32326c9a180e118ea1c3c39f45fb87c20f741eb83cf0bf64af239fc7990f36326c088811303321cc464287231db917ee00380790f361e5c64e88cf0f32326c30a83e307ba04dc0688005007e0104085803915aa19dc3d58a7112920d246548daf1aa60b440ca8189251a377c0bb89ec897f3a0c6dc879b0c2a182c754855b067b14d464242ff8696))) (q (ReplayFast.packedGroup 6 0x18541ee87750ef21a1c0d180d10276263c0698b81068202e423983fd008e01fc24ac773196a073c0168ad486831e6c1f183dd0c2a034409d898f01a62e041f08089019e252461088c50226073c03e8b1483471e6c1f083e30112033c4a48797193a0e0c2e081b30c22182c2b0817100fe04f405084b307fa30840ce85210b523aa42c88c90833b1e6c1f083e30112033c4a4861507ba04ec65d802f131d066e3cd83e107c6022406789491142213c3ea8797193a0e0c2e081b30f32326c3c686110e1e159c3bc8687017a158428b807f07de12cc05040bd8f3618541f183dd01a2035405e41138f360f841f18089019e25243cb8c9d070617040d9861507ba05d465a80d1005e02f609d898e81731e6c1f083e30112033c4a480b70f4621243ea8797193a0e0c2e081b30c22182c05c83ef07fa011c03f84eb02e6125409e84751a4e16ac42a40b98c5a1e6c1f083e30112033c4a480b70f4622843ea8797193a0e0c2e0879919361e3430a861108de18ec33780b900fa01fc58a80a1039e12cc5c086870a2902e60d992ba816f1e5c3cd8c9d070606cc04487991936185430883e307c21f2c05b8b810172263c2b7834b025e04b401580d101aa033c63a8949005a00bc56a8c21017a07040e78b1500fa14b416683ef07fa011c275884c817b0f7405dc3d7062102e630a83e307ba02e409b87dd1b7102e644780890f321e6c64d878d07c60f840898c850ac602e44a480cf111a04cc028805315aa19dc1a48d171b0e1d240b2819c81731e643cd8c9b022632142b1885b0fc21e5c64e85c1036602243c6819b07720d241a08ad5033202ec086813314e2178430281a3017a02e465a419b911e1e6c05b8b810f32326c0898c850ac6066c40e8797193a0e0c0d9878d078a21e43ee87470e4606640868a710736246e1758bee90f318541f183dd07ae04ec43c800b062121e63cd88cf173d02ee1f183dd0c2a04ec9a1879b119e02ea0cdc79b119e18541f183dd07820b441668ad5162a066c09d804b173d066e3cc879b19361e343ee813310f21d2a089c79b016e2e04447881d0f2e32741c181b301121e6464d878d07c60f840878115022629c40cc834107420f140cd87dd0266039c0678c751292159c16882cd0e962b5458a88798c9a13d20cdc79b011218541f183e107ba04ec461879b119e0b4456a80bb8096001205bc81d0fc21f2c3cb879b193a0e0c0d980890f32326c3c683e307c21c441a28879131e066c2fb85630ad632146108db9021e0454538819907420f14065894901761e6c30a83dd07760b4405b8ad50346015c538810f254502ee3cd87991936066c2b58c210ac632142fb87cb10f2263c1a2881d0fc21e5c64e8383036602243c68cf9021e0454538819907420f140d182d101762b5402b8cb483371e6c3cc8c9b0f2e327438880890336347a446c05100a61eaa0cdc3e307ba1e6c3cc8c9b0f9621e44c78615111a034409b83450f2e3274388878d111e1d1c40e87e1070606cc04483e102ca0674642810f022a29c40cc83a103360f1405b88c2833b216c3f087970f3632742e081b301121e6464d878d07c60f843918199021a29c42f08605033a02e4461c0cb129122363cc879b19360d143cb8c9d0e221e34447874b0f9621e44c7888d1b21228e3918198911b22343cb879b193a1e6464d87111b7219343cc879b19360bdc0b18089119e0f8c1f083dd0266033c4a4807f0142228c3d582490496008c92a48a38c2a11cc00b83fd01f1223632687990f36326c1a28797193a1c441c185c101120f841ee8cf519f24ae409981c1196a092c1108ad490f30d140d9856f01a604b240fc1b50b82034c2b048179b2a36423dac79923e11cfe198872e899306d4964436391261f3217fc3c31d05030640f83c481131e6c06080890fbd03063cd80c1131e1e5c64e87991936185430883dd07ae004400780130a5a0c4463a8bfd170107e6315866c832b18b4313410b8f360f841e7829d05762d6a06ec007000902263cd80c1131e02243cc879b19360d2c2b7878d0c160f8c1f083cf019a0074010801f007a00ec0d687ab0cee29c46d78d531c5e0bfc0ca81890e32377c3a4888d0f5a205c06e82bb1c9a0a745ad40dd8f2e1e6c64e824d06e22fbc1bc8362811302243cd80c1131e1e6430a861107c20f741eb83cf1292037443c810b00560074010801f0086308427781f90c9a09042648b5b058618dc336862b0e7d13263cd860b079e0f8c0d68a710f32326c060898f069615bc0da80790f1a0b2405280c71a5e1edc17f87a50e3222443a441f98f36252443c810b00863084277860b079e0f8c00e81ad14e2007c010802b0182263c1f083dd048e1ed415d8b5b014a07e469d8d2f24f20bfc31f8d5a83f31e6c085801f07c20f3c4a4802b10f2010c61084ef07ba091c3da82bb16b6008497385bd099207e23dac1c10f3603044c781b500f21e5c64e824d04f62c541c082cd04da031c40488a30f6916f63cd92e70db1042e43c879b129203044c783e107ba10bc0858c21005e13bc2de87b90492067c0fb81ff25ce13223dcc79b0f320f841ee86370cda187431693070da916f665c8ccd0f36182c26f8ce1099a318a085c79b0182263c4a48879085e185423792770cba000430583e107ba0f3c08584c909b24b9c24f81f70576026c13d82448993) (q (ReplayFast.packedGroup 6 0xbf20cec0b9016e03f4044879b0c2a184430583e307ba0f3c09e81a914e2050c64885a7033a263c09b87dd0a42347c7358e99095e122c023419b817202dc07e879b0c22182c1f183cf033604f40d48a71028616ac648419b8f321e6c64d85670f2e327438780b9016e03f41c185c1036602243c686150c220f8c1ee8587131e04dc06881710fae1f6c3d287a910a222a428b877907de12bc02384911a3d02e605b80fd0f2e1e6c64e83830b821e6464d861507c60f7405c813d033600ac19e8c750b0e263c1a081368b0f159c0d9834b01aa10be0988b9102e10d063cc879b19360cf463a85670f2e3274387819b017204f41c185c10366058c467878d01a200240b8800501e61f5401f80410f462b543d5888f06921d2a19ec19b01721e6c2c38c910b4602dc30a86110a4e03f43cd88cf0c2a182c1f183dd079e00340028021035a156c5388c850202263c09b87dd097d066e3cd80b9027a066c19e8c7483371e643cd8c9b07c20f3c1eb83dd016e03f495e898f069615bc1f18089019e25243cb8c9d070617040d9878d0c2a1c3c06a819b02e21e8c3eb87cb111e1e94098874b10a200bc326851718420fbc239433d8f360f841e783d707ba02dc07e92bd131e0f8c04480cf129202e42c38c910b46233c30a860b0d52001419e87ad005a2b54217855b068232140808a708f5b1e6c1f083e30112033c4a480b701fa185465a887b00fe4c34050433d8f360f841e783d707ba03f495e898f07c6022406789490c2a182c61088c5005e10bc66a855b067a3332354c79b07c20f3c1eb83dd016e03f495e898f07c6022406789490172161c64885a30d5230840178ced0e063352354c6150c22101429345dd8012003429645878b0e02e405b80fd02c6182c1f183cf035a056a2b1c2890d5d0d0630580fd017f0f3c1f181ac817302dc07e80890f36182c1f183cf035229c405c8c910286176c67e8341131e03fc0cc80bf01a62e046f987970f3632743b1891a817f1e643cd8c9b069615bc3cb8c9d070617040d980890f1a0f8c1f081710faa1e8c3e5885b0262181401580bf1c190d063cd83cf0c1602dc07e83e3035229c40a1861507ba158a05cc0b701fa1e6c30a83e307ba02e41a0898f0ac704dc3ee8dea86831e6c3cc8c9b01721e5c64e819d18ea1c3c6f5419d8f360f3c30580b701fa0f8c0d48a710c22040464284f90b51054e27c8526817b1e6c00b800d0802102c6108c75017a0672089c62d021718e431340b98f360f3c30580b701fa0f8c0d4813f14e102de3cb879b193a0e0c2e081b3119e1e6464d878d0c2a18441ee83d7016e1e8c3ea88a10172042c08986870a2a1de43bb8b810e1e0c4463a80d10fba03bc0b8898f0ade0d2c09687c90f9a1eb43d2885310ba0d0458a869d0d5200142b192450a4e13cc3f0847909f2318c64285dd0c0a14fc27384e308362524610803d02a51f863cb879b193a0e0c05b87a3114217043c681130d0e0f7405c8799193614545c083d7062206cc3ea80d102e204f41f18c9102864c6c5384563827a02243cd86110c1612bc2d5852126da32421a0c7970f3632742e081b3016e1e8c3ea83dd01721e343cc8c9b1142044c343851517020f5c18880d10ac202241f183e100fa230a089c10b016e1e8c3ea80890f36233c30884b3068233e4939819b022631d41fe8c208683158c3cd808907ae0f8405c8293162a042c46783e300fa09ac4a483411b3d158e3cd808907ae0f8405c8293162a042c46783e31b66346403e8949068349cc067410b817202243cd83e107ae011c0858293162a1dcc0418d188217011c05c80b70f4622843ea87970f3632742e081b301121e6464d878d07c60f841ee83d70d0e14545c0831101a2158403f88c2817302dc3d188a110921e5c3cd8c9d07061704467879919361e3430a86110c1602e4005810b0ac61a1c31885150ef22e043878c750fc2011c35693370cf60c2c29683ef08c2135c270834109311f863cd8797193a1e6464d8383016e1e8c45085c10f1a158c34387790e1e31d428a8b810216185430883fd061614b22b1c10b017202dc3d1884f0f2e1e6c64e85c10112233c3cc8c9b0c2a18441f183dd0ac612cc1f783fd18ea1c3c2b3851701a203544c79273026d158e05c810b008e002c044879b119e12549248cf8892b1e6c467834180fe252401e8004860318cc20b42fd896209b63b980468217070405b87a3101e1e5c3cd8c9d07061e6464d826d02162e04388834505f909b605c800b0f36233c3cc8c9b0f5619dc9248dae821702e40e080b70f4620243cd81cf04562c543cb879b193a0e0c04483e307c2032c4a4807d059a34141368cf1049a042a059c55306661cc202ec79b016601f402e8b1483471c441a2830080bb002c0e7805d00c6039c9a140b9816e1e8c3ea87970f3632742e081b301121e6464d83e307c2033c4a4819b18ea068c3888b810682158403e8b15039e02e461088c501ce067205cc0890f360f841f180cf12921e5c64e85c1036602dc3d187d503461e6464d871117020d042b0807f0142066c63a861501724ad21a0c79b033631d41f083e30112033c4a488490faa1e5c64e85c10c2a18441ee80d1068204ec296898f07de0ff4023807f09d6125424c41a38f3602dc3d1819b18ea0f841f18089019e252445087d50f2e32741c185c10f1a) (ReplayFast.packedGroup 6 0x157c38c87491122225444b88931102218c42e88430fa2181422d81310a1e0fbc3eec0d10fb714b463c47a58f2e182c1e783e30bf600740d68a750362007c010802b00ba1e6464f842b184e193c276879b0f1a0f843d48677129a00fc16a89930f4a1ba435c87b989be0b0c3d647a58f2e1e6464f834b0ad6017432784ed0f1a1854305887f1106220443188950f9e21143a4812f08b21e8e38c853d0f4517ee02e87970f32327c2158c270c9e0f8c30a860b07c20f741e780cd129a1e940138025027206b44c98a75005e32e466c80a50bf60b0c5af47a580ba1e5c3cc8c9f0856309c327860b0f72354c73c87a51d1e13642618c688f731e5c1f083e3019a2534215879b0f32182c1e786770bf6137c3d681f705851eb63cb8c6900ba2d7c35f87de8f4b1e5c1f083e3019a253402e8799193e10ac613864f0002234c6a98cd90916067c05a8633082a127c68b45fb8f361e643dc867688571e6c3cb86150c161f2c4a685fb096a10ac26c87ad0f4a11c431b87db25cd1e962fd87ad0d7210ac02e87970f96253427882d5036e1e6464f878d07c6185430583cf005600740218041035a2b6c4c98a750ca20d242b786e910fe220444a87cf0e9204bc38c87a48fb70a543e5879b0f3218541f083dd079e11c4237862b0cde07dc12282bb0fb61f743f0925b198e02d468247e1999a02d468847dd800209ec24f809a8fb7351c92d8d3a8bf71e5c3e5894d0f3618541f083cf18d217ec3ed87dd004a008c23887df05864cc431b887c8fbf1e5c634879b16be1b640548d5a8fbb1e5c63487db0bf61f2c4a6879b07c6185430583dd079e04e40d6899314ea029c65c8d5b005a1b6456d92770cba229a3edc5fb00ba13943cb87cb129a0b540db8799193e1e341f1860b079e00ac00e8043035a2b6c53a8651014e1ba406288830fab218c3dd47cb87c60f8491c45fb80021e5c02e87990c2a182c1f083cf0d721afc5af82c3149a0804011801f004e264c5dc929f0bf51eb6305842b09bd1ea63cd879907c60f84066803d007619da3d3c2d509e2030a3d2c1010f47157c64547738f2e1db646980048d531e6431c872c8bf7157c17e4587929a068456d4517892212cc62444f586920d2c56d84e180ae264a25fc4ed0c9e15ac4e0449581c60012245c05d0f2e18541f083dd049611c456d82c7858e309a22bc551024102f63cd8797017a011a17ec79717920bf464542fb836a0d2c2b7812d05f61d2a221c3e90c2a110c21e863b08e510be3cd87990c7619ba1a0c7990e46040c56c894b005a32f219ec79918690bf60818dba83471a0c31340b9817227ac4e7814d135502e605c8a4102862fa20cecde70dc2377a0cdc3fd096505c61f491fa82c705346f940fba50e1baa067c05d0f322fcc3288a9a8173051c0a08a6c816f017437086bf1bc63b44748859318b9028632086d2811307b4717405d816e0284308808907ae0f8c3cd805d13da060c30583e1079e02e400f8021003a032c6af84bf035a252453880a7014a318c5ad82bb09b20dc42d1816081730f5c044861107c61e6c02e89ed030a02dc00487de816f02241f1879b0142347c1f080cf12924cf467240a187ae022430883e30f3601744f681850f2e32743cc8c9b0e1e1c442fd405d81121e5c3cd8c9d0f32326c1f183e107ba0f5c1e780b701fa017406792bd1292263c050804700fe32d4017802d18422b5468f8711170202e405ec6b30ee6346205cc3e107ae13d40e78e190cc64c9414940a18f321e6c64d83e1079e0f5c1ee80b701fa017495e898f069615bc1f18089019e252405c8797193a0e0c2e080a10e1e1c4463a8b81033a4c1461088c5005e32d40d1807d01a24c5c58a40a1811202e430884af017a12c434387990f36326c1f083cf07ae0f7405b80fd00ba4af44c7834b0ade0f8c067894902c61e5c64e878d19ca4d3c68f812b005e00b4326807d1b22308456a8b15260a13d407d405d83661e5c3cd8c9d0b820e0c015819b18ea0674050817302e2263c3cc8c9b0ade0d2c0d180d31702034446786150c220f741eb852d06220034319805d008e125420a405d8f2e1e6c64e85c1070600ac0cd8c75033a05c44c78799193615bc1a581a301a2185430880d317020f741eb852d062206cc050817301120f8c1f083fd00ba230a050c79b0056066c63a8171131e1e5c64e85c1070606743cc8c9b0ade0d2c0d180d31702034405c80b701fa02243c686150c22182c1f183cf0fb61ea4454852b0a5a0bf405083fd0962308434384570eee0bac5f78763192213e4642810111790bf63cb879b193a17041c1802b033631d40ce8171131e1e6464d856f0696068c06886150c220bf40698b8107ba0f5c188852d0c6600341f787d90f4e212c05c8089119e121c20a8461067a1254243860b09323464270933709ad0cf63cd88cf0f2e32742e083830056066c63a819d02e2263c3cc8c9b0ade0d2c0d180d10c2a184429683dd01a62e041eb83110c660034243841501121dac24a8d2685fb1f6c3d488a90faa1e8c447879b0056066c63a8171131e1e5c64e85c107061e6464d856f06961e343b68746834706cc2174171833a02e405b80fd0f2e1e6c64e83830b8206cc044879919361e3430a861107c60f841ee83d7026e1f7407380d1170205c43eb87db0f4a1ea440888a903461de40e086870526))))) (q (q (q (ReplayFast.packedGroup 6 0x92c027877289c303440cb80510f2e0f8c30a83e107ba382c27689930a26336409c824b09c24a0456d44ed8f2e1e6464f856f09d913860288ebd009200e43cb8799193e0f841ee86490f6a0cbc760820d0e76092c27684e08a27065c024879707c6182c1e7800900a604cc4a681ad14ea029c9748c6889db144c01584ec8a2701443cb8799193e01741f183e107ba0334125858689db1e5c3cc8c9f06963af4654878d02621f4443188970df21d220cbc19700ba1e5c3cc8c9f184e193c22c8cd900a217fc25fcebd1c161e5c1ee83d7097d116602e8797184e13b43cc8c9f0ad6012420d864f08b22114431889700a21e6c3c683dd07ae18ec336862b0bc20c442658513170917863cc879b009218ec336862b00721e5c469844100ba309c2768c9f0ad6106c3278459108622043e783e30c2a182c1ee83cf01a217940d68a75036217842a7876d19ca04e467489930e7a04c22ffc03911a64d722f0c0390f2e234c2f045e58f321e6c024863b0cda18ac3cb88d3007211042a885e1a6ba145a0cbc797184e014402480390f32234c3cd83e30c2a18441f083dd005603344a680b5005e00c40cb899315b604e4125863b088219b42a8862b0a4e31e42f08d0d1a3e141468945e18f2e00e446985648a73357c6a987391ac5145e6658ce50f2e18543088cd509eb149c2828c78891719f4215c631248d01463cb8051002a10aa028c0390f2e234c1f183e100a2253406682ff80160012028c79700a2002c21542c78c8a4872028c0390f2e234c02880110009065e3cb83e307ba185409d89930f32327c02e802f09ea33942f08cba80a31e5c1f183dd0c2a04ec4c981c10092017430883d7030a145c4f880d501a631e45c2852d0c66014403e807f163231240e783fd15b610bc163405187de1e5c3cc8c9f00ba0f741e78cb509ea00b46138adb07fa4afc05e40498bf6065c3cb83e107c60124066894d00a2005c00a861508de1e6c3cc87970c22122c33b86b70c5212cc5598c4880a3065c3cb83e107c60124066894d0c2a18441ee83d7027606144c989f105fe0064028851799ea32ec05a8d2a832f012401c879711a600142b281968a1f127c04c44f58ade13c416a81b70c9e00bc063845b0f7a209c42342ff8f2e0f8c1ee86150276264c308846f0a5a309c63c802f01aa32ea0cbc7970c2a004c008846f09960bfc613404980ba1e5c3cc8c9f0092193c613865115b6013c215408b8f2e1e6464f87b5102d01463cb83e30c220f741eb80d1030a0c444f880d3170901263cb8799193e014427a8051032e14e4235808b0f2e01244a681b7005617fc43187bb018a031c28b8885104e200c43f8881112a1f443cc8c9f0f1a143c56d80570482264c2b781310e960344265451780f201743cb878d0c221ba437585e50d0e145c72e450f842201e43cd87990f2e18441f083d7044608940f581c10a1e18dc337862909660a4c6248081163117fe3cb8049129a014429c846b0116065c0158799193e01743c6880111061ba435c850f03d608dc56d83490445012602880390f2e234c024800489d303542dd84c8811700ac3cb8799193e01741f186150c220f842ff85fd09e213a44a68c4901960154029808d011601e456d8993163227c41a4837f099203543ee45398c2a0144236800d0bf512fe6c3831105f22e120cbc05d0f2e0b4c16a8adb00aa2532028c02b0f2e1e6464f805d0f1a309c276856b032e12fc4c981330a723af46a98e791b0e178422d884510c6220c2f286e923da0b5456d8051129917963cb860b0d72133426f8c688bc31e5c30a861107de14443ed4539832e1e5c25f899302661e6464f8c270ad60174276879b0f1a0f741eb8677046e09040288311129a2e1416a83450a1e1ae431b86e90cda21fc315888109964d1a287c60b07c20f3c3dc44bf832e03f43cb8799193e309c2b5805d09da00ac01c88d30f361e340da834b025e1f443e98863104e225c423874b08b60fbc25f867704824d74265c7970f32327c30a861107ba0f5c188852d170a1c4c63c44bf8f2e1e6464f878d0696309c2b5802b032e03f40da812f0fa2218c44b87490e32017427687d3104e211c22c88651106234c1f186150c160f3c6a984bf0c0a143c265853914ea31a464581ab09b2137c2ac85a30d7219fc24186e30d0e49ca287cd530f2e185430585e50bc2176c0c88c691916325c6ef84d90b46156225fc05d0f2e309c276802b0f32327c2b580fd036a0d2c09787d3104e211c22d83ef0f1a1f4443188970e9600e446986150c22143463c935d0a59065e3cb8c2700560f8c30583cf035a29d43d18993097e3af46a981971b5d12fe3cb87a31326309c015803911a61e6c3cc867704821e949ae87970f32327c1a5805d0f1a185430883dd07ae0c445c2850f097e36441f780d70fb51e963cb87a31326182c1e783e3035a29d4613802b1446367c0cb8d368a1f1e5c30583cf07c606b453a82f91ade34ac0cbc1970a1d1e8e1f1861507ba04dc3b6c0090bf71e5c215c76d00731e5c3cc8c9f00ba1e341f186150c160f3c2158c2709da193c2b585fb0056008400e81ad14ea1e9475e8d531cf236bc0cb850f132600e401f894d15b60b54053834918d2137c35c86e910fe220444a87a30e91143e0d887970f32327c2b5805d0c9e13b43c686150c22182c1a581011916) (ReplayFast.packedGroup 6 0x2efa431c79b0f321e5c4314a239d5a14d46dd49fd9586494c60948bd8c1618542af8d6b1ab6354c6b18d471a5e1e0c29e89d88f571e6402e87ab117a194c61249f1800a0bc41f083dd07ae081c0ea92f513df002418849ed8e0639da4d5cda10a6a38aa428c79b0f3226aa41bc6510ca62cd2402c6210c361e6c3cb8e79084a20dc44e8805049e097c357885093d72d5c53e86551665278e31189df8b4614024ecc79900ba32243288ac6939f1c0475249c18f361e6430a860b17d61c8438f8b8917b60cbc2af49ab969e29ec3288b4c9327091c124804305fd26463e4879b179e1af45ea498f9306261e37f87031d59250e3cd879912862ec45c68651171d260e77187011d6126064268ec4929b38fc37f8e3c929301cc6ef49459c2a002c67449438f361e645448a8b0c9e2a0a49ac6410c6e24c6311861508da11c400692489237190c31b862307c20f74123824903aa4922487cd471ac61e6c3cc86150c1634bc2af83190a7a2e945d186510c9e043a071c00b24910116311800507c618541ee82f1023e038c022813a91a72e8c467ca850ca22e92462cb2b0eba2d62461cab91576193c54f48bd8f321eac56c48af9d72124c3c186c68a7f1e6429f48a78f361e645a18b410c9e2cba450c53d1b5d225630586150abe1e6c76d8ee31d124ce46df853d1123315435e8c4e8a7f14fc44887210e3e2c82448c7990a7e06643918b5090e32274438488fa4c207ca446c64f158921fe63f875d190121f6311852f0a661404746487b8c7e21e642e87b890c732645698655183d217637f88558df63b72429c7690ec600e2428c25f0c363ad413282631a2e382c427c01103c91d863b387610071213637f8ec09093207462e875d18b5211e76384c11cf521163e4927b0eba3172421c6230c36004c20a481d8f2e2f345ea875b17a5204e3ac8be6902300e45aa87631659203e74f88098df63a62401c6bb121e029c50947f995c21aec56f47df95d226cc03f89088fbb1bfc76b47db8c16179426e47d388960fda3e8cd1b04ca3b1a3e7c22b03c91f3668d848d1d8d1f2636086bf00b91ef66f385931db51eee6f383611db51ee677187ad8df23b823d2c6ff1d351e8e7448ed10986123461489d5028629223cec6110962182c2d5879b0f2e33c46a58d331ad6355c2c9848d0e751dce3cd8a5914aa1af4506476d9cb61bec72a473d8b261e0c62e473b987630e43458af88dc7011c3cd8797185617fe35d8af70d1630ba2fdc6210c361e6c3cb84a90d591796310860b0baa190426c45e1965e301c35e8c008bab1e6c1f083cf0db21b4c32182ba80c7018c00080608b1306cc06a83470261161e17080ca8a7f2c8c91a8b4e8a730fb40b085010be206b228bc32b05ea0ebc08f45138b8a186227ac7950dd113b60dd818489c3049c091801d06ae04ea265c3830eed12fe006862b172911663178414885f18bc20c43998c0e12c218dc5730bde186217ec1b700fe16fc0ba41f983660dfc03e8174832f06cc3c8879c82a30d2c2b786050b1204b2087c7f903e1022e20984170c5e12c2028c32f05e1012600b800480731e5c3cc8c9f00ba0f841ee804900a200e4045810d1aa6193c3288c2715b61184125410d8f361e6431d845f03f1022e01c80490f2e1e6464f83e307c2022c1638539021a2534066802b08ca1162086c10d0bf6140c02880391a6e350c6af84cb0f2e002400780e501d632e4678899313e200bc016807d16c20fe2086c0391abe0144265808b00921e5c3cc8c9f11a60f8c30583e107ba0f3c63c8713170a13f42a881ad1a5e29d42fd800901c632e44c9802f005a03fc6138adb1772109c12281f50f59022e01c8d431abe1e5c30a861109ea353a02bc289095e1aca01cc051009200e43cb88d30f320f8c30a83e107ba065c02b846508be03344a6808b02a204e417e810f021a2ee43988bc919d202d42b28d2285fb0144024819700ae119422f808b07c60f743cb83e1019a253401c88d30c220f3c53a80a5014e2d7c63482fd048a0b0c21784d30c5212b4624856515650bf63cb8a75032e01241f083e300ae1194066894d014e31a421383dd0c2a054409c803902df0cbc09341518f2e0f841f18049032e015c23280cd129a117c02886150c160f741e78993097e145c0168adb048a1ed40a881ad0aba29d417e80a5177207d45af415180a20f741f08049032e015c232879713260f8c066894d08be12fc28b802d15b609140f580b50f32327c2b7834b011603440db80390c160f3c07e832f025a2ee408f87c90f9a06ac4578893027a204c3eb831b076e0e640b78bf502a227c225fc7970f32327c4c9856f06960144024819700ae119422f808b01a201741f083e3019a253427882d5036e18ec326841b00721e3430583cf09e612fc07e8551265e04b464581210f921f440d588af10c6214c441853f0dd2175435c8c970b46137225fc79707c20f8c024819700ae1194066894d0c160f741e781ad14ea02940538b5f18d2109c64586a902020bf465e8bb9005a0cec0fa8ada81171e5c1f186150c220f741eb83110276132c2968b85132613b46c84057832e014402487970f32327c02e86150c220f841ee83d709c20c4425f8b850ca22b6c125824708c2015c045852d132613b606b8c7889c3065c3cb8799193e0174270865115b600e402883e107ba)) (q (ReplayFast.packedGroup 6 0x389418c8da685a7247c0528a268223185430585590c421e6430883e107ba0f3c0888295058618dc368824705a6096c1b885a9252e233c189833b126a274c58a8929102e39e471789fd1d1d24a630586110b522dd45e08c10919f0f8c98d860b07c20f7431b82470c2a1564311861b119e048c093893505e24d0c000801d01ce105c0cf8a830e0224a2541c79917162fd460c48cf95122c544678e2f1b5e3a3c18c8e7913fb130c44748cf8f32276454d88cf12fb182c30885a90f3204e4390883f18f90b4e1f083dd079e04441618637048e1b4435c86150c16156431186210f321e5c308825105ea0cec49a82f312fa16942408a9505a627f45418e251cf23a2470087ab04321c7c5478aa38eba2b5a541c3e107ba091c3cc841d0a663ac47508e2b1c0e292410c864f157527f61f083dd048e205c272c6ff1d890b4e1f083dd048e1e6416989290a66389473c84e51c0124a61f083dd048e1e647508e2b1c0e13963d5821915b50b4e3cd87990f2e2ffc60c8c13182e30545518bbb12521394328834905a60e741bc81b7251125f6311861107ae4a5c4be815f02c2045c4e7c005011e03a4276497d87c20f74123879912fa273c4e9c87d1c4a39e47448e010f5620fc10c871f1595273e43f88171d8925f61f083dd048e2c544be887d1c4a39e47448e01107e2d8243ec87d12ff14cc758497d90fe2ffc74484c31d3d04e671f83191b7d044630a860b0ab22c5431186210f361e641f1861107c20f741e7825904ba0dc42d4931b02720c4c19d82eb022218dc26f9297123a22342228677048a25c600e92490096048248ec60b09be3b6c73f8e95067a130c5bc488d8c1618442d48b1509be4a5c4468e251cea3a0c15484c72411223630586110b5218542ac8b15099a260c56a82a916e10cf673f85331d49044630d83dd079e0cec1f18b152636182c30885a90c2a156431186210f360f841eb864b048e1b6449a84d90906121c54a92d70222024c149924516f60cf40cf8009102e0a847128e771afa3a0c7008e5d0a12086417c8922902f1e644fe925311190cf63cc83410f561ce438f8b751dc1044658a86230c42120c54a87990c2a182c2ac8611000a2fbc92481110a4e067c078833d06821c7c40b89d312fe034c5b54341948e2cd4052892c867b2dd46048b6912fa035c6cc41398c161844310825d06e216a430a8559162a14fc09c86b90552389456a8e3e8273188412e837104b204e431b89ce8343130c74a41398c2a182c2ac853f07c64c6c30885a90c46188430d879b0f320f841ee83d70c96091c36c84d909062a541a08aad0002024c0938293248a2f5409c819f067a2e3448e8b8f150606844b84bd587c618541ee8009026e018a556c6230c42182c30885a909060d041eb92d7152a0f841ee8247000a2fbc556894314e12ab6044819f003a2f54545c7990f561c843938a8a81131e645fa87ab01122ab25f7c6210c360f841eb92450a1e0a4a1a0c61508da0ff45f7433d8f322fd460c834106792fd6390872718292fbe310861b07c20f5c922924f05252fa64fe8c150ca22a8a5f0c25d04060bd25efc473001214b25edc6410c42184430583e1079e2f4c2d44bd98f0606643d58bd59c5e0c646d74bd386e20aaa41fcbbf107e376a5dfc5910b1a375a5d6c7dd1db52eae7528eb91dae1e6430a8611177e3b4c00b87390a4e399c2828c6e950f1e6c3cc8bad175619445434acf8f32017464a8651159d02f630586150aba38fc6e38e351c7a368405e8e2a97931e6c3cb805d191e1d745f14bc19be63ac42c78e9e977f1854308852b0f323b5c9058eb91b1e3a9476985090e7231ba5dcc73917492ede7448bb18df63a0a41cc53710712e7e3878ac0972b1eac5ca86e1173b1bec7654b958eb2218a5c4c6230c3649bc20a4b858df63af24f6c9ed1d112e0e3708c5697031d943ac8c5a960b1e6c3cb920b1d8e316c62b868b16092dee6ef80671a2d17863cd85e096f31e5c6298c550eb631325bac797183230443ad8c1696e349640f9487f8f2e21fc4298be10eb62f7a4eeceb10dfa3b82439cea50a6a36d229bc88b10e509b62c78c4c817b1e0c2c885371901020e1f1861107ae060c258873b04da1e0c2608b0d13ba02f4041804695ab2b5471a4ae18f363b5c74d8ead098216345704b6184322a9243ec79910fa14cc7508ddb0f56164c38f8b5f959230743298aca95a70f8c30a83dd15a603945adc04b02752d568fb882a965f37cc0338d268f9b1a24023426d9d363a443c1826c8e77184430585ab0f361e5c7638e950f7a1f3439d4b2387c20f5c937829303a2002c91d4b1d9d121bfc7434b199bbe01d47474b1595ea35aa57cc65518bd2bd637d8d5e95c3480c59f487f8f2e21fc5ec4adb8e3e2aa2564c79b0f32306c6468655159127ae3cd879913d52b663288bc095ab38ac6e387830a6616446404ad38f361e641f1861507ba19dc026813b002e48ea53eced70a7a36d2511ca2314fa3a1a511ca7b14452b1e6338b4315871af462f48918f36224459e4ab98f320174644864f18312ace5cb8a9f8e42314254dc79b0f32320c3908ba2951b142439c8c6a9517494c5624a8994f629f673b85371b4d29ee299853d1b5927f63cd89fc93e3188c4f84a718e023a8252ec9cf1dad29363808e2a94931eac3cd879910c61d745478beb0caa) (q (ReplayFast.packedGroup 6 0x21cc4be8a23067a0a8c2fd84cd1d0e14fc0fe8abb926220da2fdcb150112190c32389f1067a21f44be82a30c7a21cc1f083cf0582182c26f86210c361e6c3cc87970c2a0f5c5a08b43114e1b84328846d08e22c0453c822b0d5e17ec14449f18112190c30586150c8e15641f083cf10fa0b0455d81ff03fa27c255dc6210c46182c58a864309be2aec0d084810c7a294430a881708e22a6c564c01f00092aee32386430c7a1e6c3cc8c4f18aa31444488ed71d721c843288b9703fa2ad255bc913014e2862544c8c31512229a528ce79099a3ae2486cb150c4209644868a9511f224e652880a512712ace3cd87990f2e2f2c6278c5518a2314c55a86510eba3b12556cab318a90cf619e8ed6954b012c1254a9b8c2a100423648f9815202c447c487d811218845f086150c1602243238559162a190c26f863d0c42186c3cd87970c220dc42d4929703422a4454d82510d5e2c1443e887312fe2c0441f8b8290fb044443e8ed09537185430585590f2e2a345a38b45167e1d6c4bf4a918c1618442d486150ab21e6c3cc8295151a25fc41f8c5918ae317438f86bd1dad2a3644881111db520de3cc883695170f3c1f082c30c16137c3cd87991c6a38bc54385e10f56230c544c6bd15f1230e3cd8799118525f64be8e5691a71e6c3cc88d295071e6456c8a8e93a72a443288bd092ff3a244bf8ee29357274c71e487d8f361e5c6278c530d162c0a439ce791d8214cc750479f8f321e7a044c6150c16022431f863910fa21cc297872b0ab60bd448d835f150626aa543ce25099a38d2541c9ed162a133475287031db5038e10f821919c2038c70749ab962a0f0c1e783e10586182c26f879b0f322d045a18a790ca220147264873962a022431f887d07860f3c1f082c30c16137c31c879907c61cc41898333035a24344d58a83150e21cc4f64a878f361e643cb8b41168e2d0c5a28b270eba3a24762864f16e12a0e58a863f0c72182c26f83e3079e1e643988333035a24341758a83241221cc0378e4290e713344394a8380de395253bc60b162a137c31186210f2e12140d08b47168a2cfc904875b1dc127ae1eb83cf06e526ae4d58e24921b1e6c3cc83e307c22cf45a68b51169e283c35d80a71d722434428864f019a0154598487d962a0f3c1f080890c7e0b0c30584df0c72188430a861104ba0dc42d49297034221f4395855b123629dc53d487d962a022431f860b09be184431083cf07c20b0c12e83710b524a5c0d087990e6227ac19982eb10fa2cfc904883f1dc121f643e8e7f0552389243ec9ab055221ca0d0c87d034239fa53dc60b0c2216a43cd879916822d0c59f8a79107e19447624a778c1618442d484df0f3629dc7128e351c5638fc2668bbf240529de30584df055239fc75c920b1d2a2a1c26181ed156d27ae30584df0f321cc419989eb10fa22424f5c3e32636379c9058db50312297a044c08914f63ab241bc9eb106e29fc3278a7694f71c0c771479f95922b2c3278aa482231e5c308860b18aa314c5bc875d0b520dc45e540898c2a182c2ac8b1507c20f3c08882bb01120f0c53d879e928f1e6c3cb8b410d162d123cfc79916a21c6c5a743c387860a741548e5087871e7c70e408982222c5430a860b0ab2188431b85d5096a0f0c49a80890626246c4a38a7b80de25f24e9ce250a6638aa4bece4b0a66390a4a3c8171119246e31183e107ba091c0718248911b2c5473c8e2f09c2223a40bc799102e2fa2044c9350c6e0f841e78b15057614fc178891b09c2250c545808889c3393414e8e2e8787044430a860b0ab20f741e7833b07c20f3c58a82bb0a7e2a2431b879905e21384185888d053a0f0c7268bb91ca9223630a86110a561e641f083dd07ae0f3c7178e2b1c722a346ba44e187c20f3c15d853f0c42179431b861b0f361e643cb83dd048e04e435784e115ca2e8c5d38ba5150a1a2c3288eb489c32c541e1806f1c390f0e14e83191b4504e6310861b0f361e5c1f083d705160a2425286ac822318543058559162a188c310861b0c220f841e78111085604e432584df0586096412e827b06e22c8c2d49297123a12c405e84e124920c4c17581e7111a197420a887d11222c041e18e251d060aa490443c3962a185430585590c2216a426f9297123a260c1e1878312531dac01c487d898e133473a40bd8c1618442d483cf07c20b0c1ee833b017a0aa429f41398222188421586150c16156458a86230f2e0f8c30883e107ae18dc4e986d1027224d4270897d04b60bcc13d81db039e0c2c0659249000a0614295811702b20c042d4819f252e24a443e8b011d123a0c3f0883f0ed6251a4bec61b07c20f7412882eb03d2078c005824889c30f8c30a82f105ea0c2c1b8931b09c104e64e986d102221854305855907ba0f3c19d8a890c4210ac17a879b0f2e1844305837104a216a494b813915ca2e8c5d38ba10d1620fc76841398c1618442d4813912fa20fc64049d38c6e1884088842b0c46186c3cd86110c160f841ee83cf04b2097436c827b06e213642d48483096600644e9833b05d6492412481e693a70f8c310825d06e24c6c1f0811104b209ec065842b0c2a182c2ac853f13a6048c09382f106164d0a4e9c3e3162a4c6c30a860b0ab21e643cb89d303320b4c38f8a7b16022ed474489fd8ed63a0a4e9ca4d123f0c643808dac919f) (ReplayFast.packedGroup 6 0xaa499640bd8c7e2b62026c0bd080210dc38c83dd079e0cec0448551004a188412e82590c460f8c1b8931b0866013221bc63b0c82022429f842d0aa220dc75c8bd91d8910ce04486410e32188c30a86110c160f741e784dd086610dc27e853f000a0cec2fd88d2880302f458a860b0802139431b84df1c6a2a1c4be8b46920f0684451c5a3090910060448621017a1c6412c825f04ba188c3cd879907c6184430583dd07ae0f3c1b8931b09ca18dc33b84df088a228c189833b05d607cc3fb87f114ee215c44e85ab10761f9424092d7120e14bc08a811d09f203d4002840103da108c7008e83265235f2483c0890c46185430884fd261a0ff400e88d381ca14b2451c60b162a137c04486210c461e6429f844310fa068426684851d1213e43c1803916ba2d243878e8290fb214458f444388862c52428c799168e1c845a144e5817a1c641ee83cf0c96214419d8935106e1392428c7190c2a182c29f84e50abe24d441b40bd817a18ec3058b150c6e137c310825d04b2188c1f183e106e24c6c4288e35150e38fc6e387730f0602940c489411b420334043924890a32c54310825d06e202f431b82a9088701b46f341ed8c2210ac13d84b2817b02f43208719162a07b471a8e2f1c7e29ec3c184290f5507b61f18b150c4209741b8931b011202f4320871904b2188c1ee83cf05523ae442881ed067600942a8804d8242001421e84fd009a101422141ed8c42096404483e3162a09741b8931b0c820aa475c88510c461e64308860b11a6140443e85ab09022a540f6871f1145234e3208089085a15444a183191b6921f61f1862104ba0dc498d80890c4618443058501121a12042d54851962a0aa432086230f3210a421b887d0f56001438f80870ac6087c10c8ce10016383a05ec0bd0dcb1bfc71f40bd89ca0f8c58a862104ba0dc498d80890f361c6432586d904b2188c30d87990c2a184430583e107ba0f3c05e852f09fa140497f93250dca0cec49a87ab17121c7c29680e5003a03340cf834081cb001407281208dcb1b943d5871d8e4e250a372c0890c4614bc27e8b150f3218542368405000a1f2c0f6871f0e461b920f6c56303da28b405289208ac727ec0528906817b2c54305879b0e32192c36c84d90c461e6430a80bd0abe24d42b18313022a0474002808700c217ec0cf83410e723a0c672821f021d17ee310861b248a49ba043c3e307c2021c06545638f562c543cc83e307c2250c0f6872113f6029448380cd003a011205ec7190f320f741e7881713b224d419d88d303da1c845624089962a0f841e780890c82192432282c30bf614bc05e83c30ac614fc0378e568ac7158c04486450c9218ec1ee83cf12360cea2b1c85114ba2c5404486490c8202f41e183cf07c20b0c322863b0c46188430d879b0f2e185430883d70e3a3b0441b843115ca131c74d8481000a497c20084730966002c2b14ae58f361e6453c8b430ca22d0238ec85114ba2c5404486490c8202f41e185fb079e0f84161879915b62b9438e8b5c95cb1e6c3cc871f0d762d5a56dc799168e1c7c5a14abf80ba2d743288a8090a32c5404486490c8202f41e183cf07c20b0c31d8429106e01bc72640bd957e2144044863b0c920f842fd852f162a0f3c32082c30c4209743228371123602f456cc8551dc52afe42883dd011218ec32483e10492008456d4a7b8f321f241548e2f1c7a38fc3c1805d18ce194455f485190a22b643108b15011219241e783e10c820b0c12e86450c76184430583710b524a5c57282a914f6131c7478e9f1d361e0c41f8ace95cb38bc71e8e2b1c4e38fc2c68783159d2146044885108622b6e04486410c8a3a9456c86210c920f3c1f082c304ba18ec311837115b63b6c6f38005252e16445d54ad98c42022432483cf07c2190416182590c76188c1ee8429086e214412381d10009214658a80890c920f3c1f086410586191431d885115b20aa441b8b851d892b667178e3d0f5625f63c18e3e90a318840448649079e0f8432082c304ba17ec322863b0f323b5c7528eb90f561c7c1b88adb1db6379c2c88b5e8bf7022432483e10c76188c1ee8a89162a0224324864112fa0f0c1e783e10586191431d85fb085a20dc5388ec08bf719241e783e10c820b0c322863b16a2214475c85fb1d8125f60448649079e0f8432082c30c76188c31083dd04b225f4123824903a22eba4bec97d096a188458a80890c920f3c1f08641058618ec3118ad9085a29743e484c7106e3a3c2428adb811219245ed4a5d811219143208a5c95b325f40448649079e0f8432082c30f362b643e48b4d0d762d4256cc97d162a022432483cf07c21904161863b1d72214405880890c823a943108649079e0f84161825d07c6184430583711db616a498d8de715ab164452f497d811219241f0863b0c460f744be8a89848e09240058bae93e31e643cb8ed71d723b4c7638739190e1dac76d497d962a022432483cf07c2190416186450c761854305887d12fa10b42ae89f1151238bc76082a9159717ec5a34a898bc21e6c3cc8a890f5527c632486410c76188c71a8eb901c6230a4bec79b0f322ad46278c511122194475c487d962a19241e783e10c820b0c322863b085210cc40b8e2f1d723b041548b510bf71e0c7624089962a185430583e1079e022431e86430c8e156443e82c113e2)))) (q (q (ReplayFast.packedGroup 6 0x228c18ecb1507c20f3c15d83c303420c7431c82fb1d3601dc72b42fb8c16137c3cc8b4301121e341ee83cf0e3221f44288adb0676105c59e80fd05d6045453b9209163625b427c82fb01ae2cea059cb15008a10141e1860b09be0f841e782bb0f2e0f5c05983730c720bd41898429168e2d1459384170eba3b8a214cb1508523a242668eda885313841eb83cf06e60f8c98d84290f760d842668dd289c3390c2668e5088530f0c1f083cf057602b450444178f2e2d1c5a28b2715b61d7471f888f1d1110160448341008a0f841e78b1505761e6c31b86d90bca393427084b5080a278c297888d0fea2012202c9491c990d0632683e1079e011458a82bb0112188c30a8611068219041e18404868302241f083cf008a2c5415d86230c42182c1a0841709be0f0c4838ae4882f105c32683e1079e011458a82bb01121854305863f0bca395c71e89e3053a2aec2af43418c9a0f841e78045162a0aec1a083c301650d0631f8340882f1c6432683e1079e011458a82bb0112188c31086150c22105c2ea83c30c96101641b8431085a001427e840517bd105e1f083cf008a2c5415d87db082e190421483c3106d105e04487190c9a0f841e78045162a0aec31186210c2a184430583d70682278c2d1855f09fe120c49888370ac6105c08d811d02b60014075809109d9105e044864d0c161c6430a89e30abe24c43d586230c42168c24184ff008a186c3cd879705e2250c39086d10e4a105c20586af24e6067a392c6230c4202242d1848309fe278c1f1861107ae4924002819f0232148424f818502b51b463cc879718461d6c60e43418c9a0f841e78045162a0aec31183e307ba0f5c98d837305ea0cec49888370ac60d0406682052491158e72d829d1c7d0d0641b879914920d0432786530ac50d0652487ab0f321e5c3928340882f076c09c420587c60f840668007019502f675c8e790f0602f445742039cfe1b8473d404d94fa14f43708db2808b0134324860b162a190c26f86470c7a021c0228ec11d0e3b5c266871c808b0134324860b162a190c26f863d040a39e475c8a511d8a1e0c022829504061b1c05ec19910ee49b405e4045962a192431e864314a2182c26f862107c609745a383712636377c52c80a5031225046d78023065e0112102c04d0112021c324860b162a190c26f86470c46188430d879b0f2e0f8c30a83dd0f561c740d0848111464c6c20b8203040a0bc417a894304a21c9c35788170abe047c93984950275105e1f18b150c42188c044804d0c92182c32184df0e3a0684451931b09021e6c12c8837152a02a405888fd11ee194c47640878c9218f4311861508da11c4030c01f24ad013658a83cf07c20134161863700c238bc31f8e3d0c82389436880890c4618843cc879707c6021c71f87ab08021c742618e270902228c98d87cb04b6292454a87450ca6193c20b474594921eac3cc87970e891f2e71f83cf07c20b0c36880870c6e38bc31f8e3d0c82389431186210c361e6c3cc879704a21abc71892731c721dac663873908a6308a030c3cf07c20134161863f00c22b623a2c7450e4b2a0c328875d1555105e5518a9680c30f3c1f0804d058618fc31b8061130102f63cc92330849021e31f83dd079e24d405e833b268901861e783e1009a0b0c320863f0c6e188c310861107ba0f5c030837104b60bd4179833b1262021c40b811b023a273c0ac40878e4a1eaa030c621162a0f3c1f0804d0586190431f86370da20a54311879907c64c6c05e84010e3a1f2c297841704b60bd41798313023a04540f980050fee021c42b8061107620542fd819f0e8a108c39c8e82902b188c00281db0112184430583dd07ae16ac27f924b0621105e3e5852f079e0f8402682c30da2022431080bd0e3a18fc320840107c64c6c14a86230c361e6c3cb82510d5e2054240848524e613e420b831303e61fdc42b883b24ca108c22986f919c9105e3cc861b162a0f8c1f080cd0f56190431b862307ba0f5c17889430e421d140cf84170032005c1884815962a485c26192648f970f3c1f0804d05861b4405e87ab0e4a205a3a2ca47014e24b238ec79b11861c7432a865118011c763cd879918be194c60144018f56185430583dd079e157c19d83a38e3a205a05ec0890c8218fc31b86230c421854308860b08da24d42af850109fa16ac1fe8480809b022458a86230c421e6c3cc83e304b2013405e86410c76191471e8ec11dae0aa441b842915ca131c74d848111462a5498d8803157d02f60268b150c16100405e8e3d0c7e18e426f8a8715ca38ba18ecb1500e23a3a05ec621162a1004026825d0f361e643c683e30c160dc498d80bd09be02cc32686390cee10dc7438ee31bde11142668b47168629e45068b7107460d240c4831d102a209c37d88990e8902ce3058b1509be0f8c98d80890f32192c3e588371d7229446ef8773031202cc6d747cb8c162c5426f83e32636188c30a846d08e224c400680050f9613945728a0d1bbe06246d744e587c62c5498d86210c361e6c0d0924509ca13344018dd31b4e062450c44e587c64c6c3cb8edb1bce36d47698ec703121dac50b4401809a2c5430a860b080238f431f863909be38d45438a8b08da11c4006862104ba2c5431183e306e2492498d8dc71b4206243b944378c6e48da219c21f03e1100602680bd162a) (q (ReplayFast.packedGroup 6 0xf5c0ef830b249206040668097054b1bfc597429780861e6c34086d50da60a5425a82f10626223c93241fd8f2e0f8c30a83dd07ae18cc3178139000208140068013002e04ec188811f0626223c6a38e891d06380473d87e11afa1dac17c8918827318549248471082503be30584d907d612d424392ff0a0213fc2978503081203bc7128e2f1c421094225883524420fca077c5030a5e03bc178831303e6223c3fb8e5d10ae20c41fd40ef8a06185430882f70a5a492c185801d033e03bc20f8e791c02397410c892281df20d441d889b10ae20a43fb83f3245a07ba054c0430f361a04369860b0daa13641f580890c4e0a5425a91f50f2e18541ee83d7079e157c19d850109fa0bc417a92ff0a060bdc12886b3015218b4315831101de03b404f813901661e6c3cc81fd088a19dc10882971c6234146fb8e210922248a14bc1ef0fee215c41d922724ca07fe29e842483fb07f47188d051bee07fc71041fd83fa380473d8e5d1a2207fe248826b26c107f690d8b7082730f741e7833b0c1618542af8d471a76358c6978d571a8633c418c853d09222e4a054c3e3263602a405881d115b2182c30a855f080204e20e8c3e107ba075c12341398f2e39e47628ddf1b5e3af475a81890a7a1dac53140b18c2a100c23640a987ba0f3c19d8d3b121e354a044c0430f321854305808924021cba044c0430f361a04369860b0daa13641f586110b52120c1f1931b052a12d48fa861507c20f742ac80b10152022409c8971032a091209cc0430f361e6430a86750cde18a4315927308dd022602191f50f361a0436984b50daa0a541f1931b016202a430584d907d618442d4848307c20f740448ead1c7a3b047718def0b2204e401592491536002c4a2824704321e7a09ccec11c7a18541f083dd049211c4674821f0f3d022614a80a90c2a182c2ac8139149a0c4c14a81f30fee215c41d80890dfe25fa0cbc24903b2492209cc61507c20f74093801d049211c453883a30f5502a630a860b0ab218442d48a2301523ab47718dbb1bde062456a40b19a9e1c046b140a994460f741e7833b0c2a182c2ad80b101522932058cdd31b4e233c0c48a268153247c4474089884a1c0473b40458c2a0ffc2364043808a188c1f083dd07ae010c31e81ff03fa001417881d513de092a025ce431c9a112c7204043808a188c1f083dd008618ec544404390f6022458a86230c42182c26f804b00860684451842880872c5443d804b0786182c26f83cf07c20b0c04480450c4618841ee804311460c743268993114d010e58a887b00960f0c30584df0f2e0f3c1f082c3168a2d1c310861b0f360f5c1b98b2700861d743578adf128e3b42021c3d700960f3c58a887b07860dcc179860b09be0114021864d063a073c09c404b90f6182c58a84df079e0f8416186230c420f8c1eb825904ba0dc498d804b015206842408a9525ae02c40cb8639086e13347434197962a21ec1e783e10586188412c86230c16137c05481a109022a54025825d06e201141ee891b048e13940f640b1962a0f3c1f082c3008a1e6c38c864b0c9a197405880a71226200c99640b18f3202c43cd87970f1a23bc50c8a13142e282c4cb84f105aa178c401856b032e1ba4592885e8163285405389108153012c310887b079e0f8416182590c16137c3cb8b47168a02a402186390eb23b8a021c87b079e0f8416180450c460f741238249039e074490480051d7a010c45340a9809621ec1e783e105861c6417d864d0c95012e1f18b150c4221ec1e783e1058609741b8931b04b2182c26f80450c461e6c3cc879707ba0f5c02581a1150e02a405887c909020a9414b8cad1cfe2a5496b84bd1202238447e890311fe0e0c1698437048e073c769871111e10b4e38c87210c9623cc32682eb25120d14478404b87c62c54310887b079e0f84161825d06e24c6c12c860b09be0114311879b0f320f7402580d70c72091c124827b03a2032c00282d300860d0471782a91d710d061a080a5124e193c49d434194aa193c52140d79c7a0aa476b404b87c62c54310887b079e0f84161825d06e24c6c12c860b09be022402286230f321e5c3c6861107ba0f5c38c864b0c9a19741a085ab09022a5496b804b06760bac16984050e3e24e427c811d022a03d400285fb012612cc34380d7014a249c46c893f11ce245449b856b06861c549a740d78ee6257450e8a4f01ae363a202ca59014a2502169ca57014a24f2025cb1510f60f3c1f082c30c420964311860b09be184412e83710e320d042d58481152a0f8c98d80450c2a0f74178932305a6157c00e92490096047a169c0870f320b4c54f8c54868321ec3258621079e0f8416182590112011431186150c22182c1ee850109fe157c1a0811d000a07442ee824486830f8c310887b079e0f84161825d06e24c6c12c80450c460f741789323003a4924569811e816701b46f740878f32021c9188198810f1c7c3938b9a808b02cc04383e1008a0f3c58a86430582192430584df0c8e18f41a088371d7229445658ec0868302cc321863d008a2c541a08e4d05463ae21a0c0b30112021c324860b162a190c26f8647008a188c31083e307ae0f3c3d5871d034202c427087c911461eec76b931b06e627045478653146102ce1a080b30c7619144c040b38682011404486230c42182c20284df0166) (ReplayFast.packedGroup 6 0x18cc37d92248163100442681eb016e065c29c82ab011202c427c80e30fba1eac3c1885481c7187c30a846d008a101c09c40b183d602dc0cb85390c3e13f405887ab102e038c3c18563099a358a071c7ab0c3e02243cc8ed70e3e158c20e80e31551158e044860b09be1c7221bd3710841065e30f83e107ba065c12344018a7202dc30f81eb0112185430583dd079e157c19d84fd05e202c40e884011d722f64760440188022152155c2ab0112182c21b4539816e18740f5808907c20f3c5e9860b0556022430884e58b5210de26f929685572ec404480b70c3a07ac1f083cf086e0aaa074c0e9062110de044860b09ae02dc30f861106e216ac21b84ff0a0202c429784e5034212f46ad44e583d6109441d88570fee2c6438e821103a207c4270c31305e110de04486110c1616ac41f8437034202f425ec4c11a9510de305808909ae1e5c214cb8118b9068e1f581a2830b20744298184883f1c0c74640bd81124c9a05bc0bd0112010c3cd87990f2e1854305872f0e5a0ccc2ad83ed0c4e19f434184d7016e3a7c76d8ec51da24ce43708c5f18c2105e3828ee0816f02dc5d843f380ba1e6c3cb8416816f1e6405e80430e5e0c4c199872d0a5e1854305855b07da189c05b8371086e022434184d70cfa0fcc2498eb50152107c93d43f38f3202f4021872f06260ccc396852f0c2a182c2ad83ed0c4e02dc1b884370d06022426b83f30f32010c396852f0e5e0c4c21444378d06022430584d71cfe3ae421481a11ab510a63cd8799084a20ec42b87f703e21d8410889d3179d02de044860b008602f430a87990e5a1cbc199855b07da189c34184d70cfa1e6c30885ab078602dc73c8dd31cea080c2c98c5717921f2412a8b52816f182c26b83f3015202dc93d8eb5083f1dac75e43f38982202205bc6110c1616ac3cd80a924f602dc35e875b18ad0f0e044932a830b1e5c42440bd8112182c0c2868309ae19f41e180bd0f361e641b883f31d3e3b6c7718ec51da24ce43708c5f0e723b821f9c0890c16135c3cd87970fba0fcc7608e9b1d9a1304370805d082f2f3c3ae8c6087e7182c26b8783109a01743cc86e11d22130463387391d9506160c283ed063902f60c283ed0112010c3cd86150c22182c313867d0d06135c2d585010abe02f417a811b07e637cc74f8edb1d8a3b4499c86e1179e315c0a68a5487e7022434181eb07c20f3c16186110c1616ac04484d70fba0d143c188111322214c42240bd8f72010c0c283ed0c4e094c12a860b0c2a184434185ab0a02157c27f80890cfa0f0c26b8341068a020c05e811d000a003c009852c868b184430585ab09ae37bc6b18e9b03420aa42c98b3e817b182c26b878303320d146a98a51055202f21a2c05d0c22182c2d584d7016e1b8442888471d210d0604487dc830b07ac04486110c160d0431286830b4a0d14047c3e30c220f841ee83d7079e0dc417a82f302c2057c19d8117000a0b0c0748257011e06121a2c089068219f41a283c39cfe3a1c73c8e8904061e0c02e43458c22182c1a086830b4a19f430a85590112260c41f834510fe2f2419e88730dc22c021a2c3410d0602244c1883f0c16135c30885a50cfa18542ac825515c20d1429983a38df63aa21a2ca8d16961f244f8434183d6185418e83e708da02241f083cf17a6184430583eb0b4a0d0473f8e871d121e0c41f88ca8683184430583eb0b4a135c30a8559130620fc46088c7083a232218ec0430c4d0a861f083dd048a03be00e93508113010c3cd86810da6182c26c808901de0a8417dc3e3079e168c1b882f5066614e2150c0ef0112010c3cc86150c160dc490082f481df010c8fa894d00861e6c34080890da6182c26c83eb23ea0dc40778627052f0f741eb83cf0c5a18ac17a82f306220b4c0fe833a81df010c3cd86810da6182c36a84d901120dc412d8295096a47d412f83eb00860f741e7862705ea0bcc189833b05ee07440ee80ef1cf2380410c81f324ce071a077c2f303ba0bdc17a831307d6223c0f98b710a5e1fc444e87e513be111412f887312fe0a842298a490c5e49bc3299249038e330a054c0430f321cbc39683130a5e223a044c0430f361a0436986d5052a12d48fa879901121cbc39683130a5e0bec4478d4700da374a044c0430f361a04369860b0daa13641f580890c4e0a5425a91f50c2a18441ee83d7015203bc316862b05a607f4188852d05e213f4189852f052e38f44478e86852f0224021879b0d021b4c30584d907d6184430a862701de18ac05491f50c5a0b4c0fe852d09fa14bc1ee83d706220a5c17dcd3b00da371a169c0430f361e6430a83e107ba0914152c46f0ce907f6004924881df2b6402191f50dca010c3cd86810da6182c36a84d907d647d414a80890c4e02a4077848307c64c6c25a86150c2207f427c82a505a614b492580e7003a048c0cf831316e24992169d26500861e6c34086d5052a0224178831303e61fdc42b883b0f2e47d4369860b09b20fac31380a901de0bcc12886b3054a12d4210819f2492002c31a42a580861e6c34086d30c1613641f580890c4e07f405483e30c220f841eb840f0a4249240c080cd0a1e0a920fec0430f361a0436a86d30c1613641f591f5052a022431380a901de0f8c98d84b509fa14bc0fe829724ca0a543cd8797111e0c4c17a82510d6618d41f1861107c2))) (q (ReplayFast.packedGroup 6 0x2ce43cd87990c2a0f741eb82f105ee0c440078005003e008c3d4846f0abe19dc27e821103ee140c0478259010e097c70a8e6d19d2113491e40d7808a02c40048b3907da0f8c30a86110c160f741eb83cf092a0bd4179832f0622157c0d684fd01da14040ac85aa801302c41f680450112010c30583e1079e002473f8e891d0e38943c180390106189c34184d71a8e0b0c0d082a9168d020e31489fd1cf50026041868301620fb4022808900860f8c30a860b07c20f741e786270c5a18a4315829705a60dc40049249000a157c19d81a909be0b0c3d4808f010e358c6f78dbb01ae13340c48a0c810f021c3e4853e811f3b5c6ad8a7d010e23e429f40098d060fb430a861107c20f741eb8009000e14b41888293096613f41788259090214bc1898295096a223c026c04d1c7d020e0218799008a1e6c088861d0cde19b405883ed0112184430583e107ba0f3c16180830b560dc417982f504ae0cec0e782a08107044405880430f3201143cd861d0cde084433684450112182c26b83ed0a02023c29780830626043c71e8e3f1c6a389c6e38d3b150e1cf2041c1110c160f3c1f1808901620fb404781ab0c2a14042af84ff07c20b0c0218799008a1e6c30e866f0cda19f426b861107ba0f5c17a82f104a603bc122930d061607540c0809f0f3a1cec0c28083068a38f20c2ce9f1be61e8c693411181120f3c1f082c30c22182c088833d0b550446022804301620fb4313862d0c560b4c30a86110c16140427f855f03fa14b205ed20d0fc902c605889ec816f122472e40b181c602dc34181850c2a182c2ac8611016e1a0c2d2808909ae189430e808f016209b420081c70222130405e40b781c6011405b8b390c16022426f83e30c220f841eb83cf030a0fac24084850b520dc412d8341052602540498159000a008c0d6434180861e6c3cc86150c52127433687fb08dd0616305808909be18542ac83e30c220f3c2d281850a7212f4771826d010e0dc419781ad02c10616308860b0b4a18542ac8ed7123a356a05bc089079e0f84161860b09be18440c283eb090a02dc12e418581120f3c1f082c30c16137c30a8559030a3b6c4bf84bd1121061605886110c16169404484d70c2a15643cb8401022213040c28371107e10a2088ce9b0a663a3205ec0890c16135c02280431522496a058c089017a3b6a022c045016238943da8b1d008b011405887b5022238fa19ec37104b90446058804d8df638e2022c1110d060fac02680b10112010c1f186150c160f3c7718edb1d8a38fc19e862709be35ac24088a3099a01140d583410abe0cbc1e1433d8162013471f80891db6182c26f8d6b099a0cf21e1c02300860f841ee842a8683021c3cd87990e3a0fcc0fa8891114e1c7c561433d8c2a182c2ac879b0f323b8c762897f010e31444488c4f0ca207d455a426d8c16135c74f933904d90446058804d1c7e022430584d70c2a3b8c74f81112672125417a832f0abe36fc44a853d167a07d45594111809a3b8c08880b11c7e022430584d70c2a156425e897f151a09b404381f506e22aca136c60b0c22169c30a85591d3e3ac44bf826d1be5044602680891db5021e0438799155901361a0804d07861a0c08883ed0112010c1f186150c160f841ee83cf0c4e137c24088a303560cf42af8023065e10ae002820d023e0764552433d8c160f3c1f181ab008a0fb427e8409067a05be011816e867b0cf421584cd1ac6350c2ea87830896306219ecec11b5e1e0c29e833c8857182c1e783e303560fcc3c18d631bde36ec73681890896290a1f9c79900ba319c3278c0687871a0c058861507c20f747178e3d0f0601743708e310856091c3d5846d0c5e4912026c0b102220d04044860b09ae0f0c1f683e30c2a18441eb83cf092a0bcc17a832f0abe140427e85ab035a056407684ed097a0fcc27285dd009a2284760404d8dc2013476645dd8cfa0a0412d45d59ac614f469744bd834212f2272c79718a62f2c3ae8c5487871e647178e3d1c4e1e0c26083c318cd12561f6804307c61854308860b07ba0f3c1b885ab09fe14042af8023065e083417881ab2496047c5ad8004867b185402e8c55099a354c55c86e108da01149228d56838f184430585a50c2a15644d58e2709822de2088c1110d060cf429c81c6867b184430586830b4a19f430a855901121e6c3cb8ea5067a3b1c74a887f0b1a094c63d8c7f0d162c3a088c6150c16156402183e307ba02f40e3853907d604445118023065e0494106800505e212545ad4111817a071c29c86150c16156404484e504ba0bd426f81f5065e044426688bc89cb0224308860b06e213922b5c2930ac7024c00245398c2a182c2ac808907c6135c2008a2300460cbc093934526351006308860b0b4a2de443f84c106e23a6c41f87831901071e30a860b0ab202c47178e3d1356071c1e1c7391c71071e3cc87970c22182c6438c890eba1d6c5ee8c7d016f0dc42d440b1816202dc74441398432071a05bc0b1016e022476d8139015213346b542ab8e0a1c345be41398162022476d82a91ad5038e3cc80430e5a1cbc30a860b23fd02de0588ee30f5a02c65d88b850f3202dc02180b10e5e1cb429783130c3a0f0c0718139084a065e2668af4827320ec42b87f703e21bec108922508562e52071c79900861cb4297872f06261854222846d021e) (q (ReplayFast.packedGroup 6 0x2443a80430f361e5c1f083d705f6222443d831d0c62224414486b3090e226c75c8e0f1126086411082111c6a2234670489b87ae00241f082890c2a11b43cd85e10096226c44e82610ff322543fc8ae2913b0f841ee83d7079e382c6fe844b1c01226e1f083dd07ae0f3c68b8d110896342a44ac7c90f362c1c35e8b0c912700247288e671cfe3ae47078d1b04c2112c5d948918cf61294240488d803e082a445c8370f921c722f0c79b0bc21f2459986bb166d222617d867b0012010c3cd87990f2e18541f083d70c5219b435786ad0cde11bc252824105110c761f5867b06390bee31782fa910f4d9421048818c62189a43fcce11d72087c71a487b8c1621d426f48779c1e338410b8e3490eb010c3cd86790da921ce00f80dc90df0c4417947858cf21b4a3a0c67b090106ce16a84f1070617040d988a911061d543ab86e70dd61d043c283c482ff05fc0c1838f01ed21a62e783890305219e2e185aa90cb006420a485f804e083a42dc0450582009c16c820c90b30ed40d548578af215c421d485180264bca426cd411a861862425c60325f9212618582f2908b140c21f48418c5a20fe31b862690770e3416b83e49063190420048299bb637641f2482785c611fa412c63d045a082a411d2cd0ee920861aa8248903b009c7f547fb88d61fea40dc00700bd20661a982a4902f02641c9828a902b004c20a43258c7a08d4192820c90231b8432b480b82b606ec0bc86188feb009c3fa4805863207ca401c63b08be10023fec21703911fee00684948feb18ec22f842a8fe315d415247e187ce18ac31347dd88a6108a3edc6330f3d1f2e32182b1044e082a3e3c4a708311f161d981ac8f83098c3de47bf889a108a3dec22103911ece14a86df0dad1ec619782f48f5320b43728694826704cc07947a790c222ca3d1c63308311e7e00c81e88f3b05dc0af478b87d24d523c4c4610042016a3c3cb250ce91b060d992e0836b1b04401408b87ce022a0a8c1b502a113a62b484e88f030f9c957477f80864b9a3bec1b325191dee021925a8097002402545898ad21622265c791099514563c985148ac306cc2b0439f8f320e7a3bcc2df25b51d2e3c9874a8e931e4c3a44173836605ca0bac1b302e91dde3c787888eeb1e3c3c547478f1e1e1a0dbc7930e8d031e0db80c6818706dc06146eb8f2a1baa098c1b5026104b60da812c825f06d409747738f221dd23abc7910ef11d563c887768dcf1e54373475390321f1a3a2c8190f811cf640c87b28e77215c3e2472790ae1efa392c8570f611bd6440884a8de7220440546f191262102374c87511111b96445886e8da3227443446b79136221a354c89b10cd181643286048ceb217c302465d90b61812311c8590c090f1641183c48bf720841e245e58f36010c36945bd87ce4902062c1b70189169e2f592fe8b0f06fc2c3450f8026143a180c019060111661f38458885f0f9c217453f836e1e9a29cc79526dd14061f3933a89ff009499744fd808616f227dc043256513961f39300897f15e498644bd802249f224ac3e7258d12163e4927a819b06fc06641818376060220ac3e70829032e0df80ca82ff06ec0bf41838376060a240c3eb090106b60dc81ac835306e40d444838f361bd223fc79b0de511063cd86f088270f9c209441987ce106221fc3ed09f910f61f684fa88230f9c208442b87d21102214c3e9087910061f4843e87e70fb427f43e387da14021e1c3eb090904ee0de813a826f06f409b434587d611fa1a0c3eb09050bee33d9244858b1e643ab42bf8f321d52152c7990ea5069e0dc81a6835706e40d542a18f2e1e0214bc7970efd09b63cb877c838f1e5c3bd41a187ce12fa0cbc0091c85044632191f481df224c3fe40d7878a181497288248163206c1e24089878a209c412404d85520a8c8954045857e0f2c1624009976e00243da8045008602c400483ed01ae1a0c313862b0c5218b43cc872f06261aa42a9852f0112184430583e1079e0b4c02684df05f60b0c240848504b2097425984f9012a0bac07c811101de06166b5806d1be503be0cb860b07c60f3c0d68773084a20ec42b87f701de2bd2088c7971db6383c7638e671da6363c3b5851105f22dca026c04307da1a0c313862b0c5218b430883e107ae001c14984b304b2120414a84b50152013206bc0090f6a1e6400480430e5e0c4c02286a90a5e1e6c06b861d0cda19bc2228211021e013206bc0b10012010c044860b09ae1e643978313008a1aa42a9852f07c60f841e782c3035a09741b880d7097a10943b9883b10ae1fdc58a80efa48636840c48dc681af184430585ab0162002402286a90aa60f8c1e781ad0112135c74a8d5b1b6a379c3de81a1011f0624529408787da0012004c04501121e6c3cb83e30c160f8400484df010e351c73f8e891d0e1e0c01c80830ff6023c0668e830ed639ec33e86ad248a12a40d087e11281023e59c80430f361e6433787fb0d6d021e0228009167202c41f680430f361e6430a860b07ba0f5c043861d0d0619bc3fd86b7092a0bcc17a8311065e14842af84fc810f02c4305808909be00241f6804500861e6c3cc86150c22189c314862b01ae12042598087065e157c27e852d001e001400f81fb0549021e022804301620fb4313862b0c52184406b860b0112137c24084b3079e0f8c45181ab0012) (ReplayFast.packedGroup 6 0x2fdc3458bfa819f033c54e47a58a5e108a329c7b50f49015e3298057119d2146013842a909f09ec42748098e361dda3e7c04b07c20f741eb83cf1da2385c1318e5a8db71b6c3e78df904ca34023e7c26304d634223d5c71b1db91e1603b8e4e8ef70a8c5a047798f361e5c91746538012015c4498e9e8917002c3e7431d8e0e31ca17dce9f091239c202bc05700ba1d6402b879b0f2e1844305831d0b4a0bea18ec0570c9a1114431885d0f2e1e6c466804b00860b1c00486270d0a0c743b08bec863b1e64021872f058e0f841ee87b505d6091c124800b03d2021c3bc84fc85f70c7464742cb8eb2017202bc04b0c9e015c1658b9d0c9e1a2c3b58689088a012c3cc83e107ae0f3c3b0831d0eb22fcc3d588d1162e011c64a8373051e024c04a808d02ae252c9858a731abe02945ae42cb80861e6400483e905961a2c3b087590c4e2fcc1298b168597002402587030dfe043675182c71d99015e404864f088a194c02b808b80962e7202bc7990f2e193402580430c22022c62284ad00ae0c7442e8c93126a1cb2045c487091204340458414821b1bec73540cf839e0a2a045c3e107ba0b2a02bc3e710a2022a025c91100963a7c48888090097012c06782fb021a4ccc3bd807710f619e41f4848b00ae03743c2448b80961dec33c83e911850436067887b091604341f083dd0ef604441238653088a1eac44e804a8e7f1bec39f477b80961dec48888a78c16137244ec759119d222610c81ee90f7012c08688f28f730cbc08f47859c8211546644653888a1e643cb88630ca6193c56b477b819e111417d80430f0a243c200404b80ee002408680cf088a012c48e84a9114d13ee00c8004821b033c22280430f361e64314866c819f0bec14a879b0f2e0f841eb83cf09f618bc067810d00121ee435786ad09520a2459c82bd0f0a12d43bd889d10f51dee17d83e109f6033c0868009079e0f5c3cd87970c5e1ee435786ad09520a2459c82bd0f0a12d448882951c4e1dec73a487985f2072a3dcc79900861e6c27d862f019e19bc17d83e1021a00241e78679057a07d4397885d0f32010c3cd84fb0c5e033c33782fb07c2043400483cf0cf20af40fa872f0f71033e0678ebd1222033c7478889019e231a27dc0cf09f621e4479cebd118f1be437e8ec1058e3a8243cc9110c16136406784fb10f23af430a846d0f321e5c6018705180921e648884b50f0a124a27dc7990f36010c314866f05f613ec49681f512221cbc43c920f122201dc37c8e9a90f3395403b8e9889f724443cd87970c2219f427d862910f21aba27dc0cf09f63af243cc6ad0a130a0425744fb819e13ec37c8ec089f7033c00482c711e5033e48882fb00861e643268879126e0024245893909f6142439791eb019e234a461c0432549142649b84fb122221e449c848b0c9a0bec02187991dc21cbc8f580ce89f724dc33e891110f20024163848b0c9a0bec021879b0f321e5c30a861104a21acc357862f0e5e13ec257852723d60bac493893b1186231c2848e6a918700241f483e107ba0f5c1e7800f01ee001401092bc8a13230c73085091af124ee3cd8799181a2a843288c0a9273002416386110c16169249bc8790f6a24b249ac6110c1613e42d2486da4c621b23c2c0430f361e12498c31305ee0bc23b2c6790c4d033e3b280ce925b247c17d485387d24ba400285e5121d033e0678853159d249e00483e90cfa244417d879b0f2e185430882510d661abc1ff847311b212ba3b2c79b0f321e5c3b288530eb62fb45f8865115311d963cb8bc90eca1944566875d15251d963cc879719261d745f2405792221e6c3cb8611095e1d9402b491d8c5e1e6c3cb83e107ae1acc432845900260a22460c8c11ca1246e33e86269223247448d89111dc5246e17d891b001224863da891f87c20f3c15d49118df2244248ec6fb1221246e4778910816702cc6b140eb87d618441eb85a302b60fcc00280eb09d924669af83f6922b010c3cd84d30da5244677082fb07c20f3c488891909a6245248cc911096a3b8474182fb052a1bfc39f8edd015238e248ac73f0585244677089110dfe244e3818edd058e3aa239fc0430f321bfc39f8edc9223224468f80092691243e1f083cf004e0b0a486c7b51c35241e10c81f082a71854308815292070aa40f748ff804210aa47ec02126b923e633e828104b123de4c388ce91e71bf475048ef8df6234a473c3e911b3008406e48d38df21bf477182c71d61233e3d68ee3058e2772462c79b0f2e2312202c4051a76358c18c8d2e880b101455b8b46880b1f2420248cb8c06197243ac8750f361e6456342fb85f621e416388cb119d107e20f8e9e919f3b843818ea891971bec37e8eb085331aec5ac408b8c220f841ee83010532022a464c975020228aa463c8c31d52141c6c848c38a0a14446c148bd964e1e6c45e8b2c9183396c3c18e56917b1aec59548af804e091217dc00905f61db603b876c914f01ac684489d87c20f741eb83cf0ef62272450c2a3053e34ea44ec0771c350bee00482fb1c8e01bc6a547f98f361fe243fceb91ca2010c3cd820b10fe27ac55387bb1505226e115888c912701dc72d4889801201dc726487b80ee065a43ac7c90f361e645ab86bb16b91d9631886ac8ebf3a24738844b1d890c763af87650071015e3cd87970c220f841eb805685f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec51f876b1ca907b61b08759147d077e0398e5a83a3002446786ff00120b1c42a40918c3a02440da41998dc20b2a075c04b1aae35ac6b1878300721dac6af40b7816e021430e80eb036a13cc02583e107ae0f3c0f683730332074448f81df04070a2c0ee82f283bf187c1f0809b159203320e8c61d00861e6c36a81d10efd0666025861107c20f5c0078011040a0604145809c816f021430e80eb036a017c30f86150c160f741eb83cf016e07b41b9820309a613f448f82d303320bcc17a855f040210fc925800503be0c42169c3e107ae012c14780cb0c22060c0368de319fa372c13287de84070f841eb804b051e0f3c1b9860b035236d46f38e510fa206243dd89fe83db18742798009122a074690f8202816f187405b8009122a356a05bc61d01d606d4042805f0096185430583e107ae0f3c1b9828f016e2eb42698d331a7e351c6ab8d6b19e2157c1b085d504ca2baa05bc3e107ae012c147861d079e03ac0da837300861e6c3cb81990f6a247c36a8ec71ca21f4405b41b58b460d02075c09101d504560bb852c81231844025808508f20fcc20484b307c6017c30f80430f361e6430a860b079e06b40ad8091000a10d4004855f0efe1cbc100891e81d702143cd80eb00120454490877e8333010c3cd87b5123e1b540e841858ed62bc208ac0eb00be182c04284790c2a157c1f140eb8c3a245422140b38eb62902042c05f0c3a13cc30f804b0c160f841ee83d7079e179445181a9010a0dcc00482c7090203ac1288115052602cc0498db51bce080c0028d5b0042009c0c4833b048a21dc71a831913e5045630e863303d902ce43a860b079e06a4025879b07c20f741eb8293011a024c00280270676045405987210f062e646b581b510f904561ee83cf067610140cc40eb879e18742f283e104b20b0c39f8184810b187c1ee83d701d618cc1798311002e001402f83cf07ae0f841ee86110c3a187c45180eb01ca060c31985e500960a4c12d86db05e60c4400b852101e64af430581a9003e021448f81150ff207463dd81fa81d718742f281d101d607ec004825b04ba12040f6890f09fd07ee3b08e5a833f012c3bc8e4e81d7074402f83cf0c3a187c45185e50096010c1f083dd07ae09343dd82f305ea03ac163833b004e10040cf82c11136103a0cfc61d0bca010c30a83e1079e11cc33182c1041503ae30e861f114609342f287bb07c20f3c075856b0ebe07ec0cf85e104020af20fdc79b0f3218b416981fb0ced1d7e2b5861d0bca1eec126804b07c20f5c1e7801f058222842f0875f081f0a2c20787f88ebf18b40eb875f106e0d846ef440f849a012c207456b8c3a17943dd824d009618541f083d7079e11b4316828b05821fe4207c7cf06c2378c1318dc281d71874025861101d6187c1ee83d7000a0bfe008800f062107461e7861d0bca0f8420781d105fe093416042ff881e07441e7861d0bca0f8417f800905810bfe021861d0bca103c0e8890f0802187c30a856b0c5a0bfc23947799cb623044948e548ad718742f2840f03a2243c163921509ff187c30e804b07c20f5c12d856b0901103e30e861f114617942798edb1bce103c37f8202881f00248fc41d1932222f208ac9ff0ff22b7448480a51ab503ae2598480816f2bbc578868915d1017e05b804309fe002402f40e5893e120205bc0e501d602da072c61f087e03ac002840f0c3e0f8c07585a3087e1854308860b079e14b40d580e481d71e6c01280230012247c3bf40b781d61dec0758551016d03ae2a880090c3a187c1eb83cf05e60bc41b9811b0b4603ac0ad800501220d0205bc61f016e077c00240b78012187430f804b0c220f741eb83cf062218d405b832f05ea0dcc2d1856509660d0205bc61f03fa0b4a02fc61d0c3e010c30583e107ba0f5c1e785e5114613fc05b82c103560dcc17982f50ef20cbc08a877b00be074416981fd062107461f083cf0c3a1794160861508da0744461820500c621fa461c61f0009017e30e85e50c2a18b40eb81df08da017c43fc19f0bc221fa3bdc61f07ba0f5c319804906211de630a861107ba0f5c21f812101ce14b43198310816f18741e783d70c3e228c1b982f505e6012c30a861107c2000400e811d0902033421f8409096614b4076830b0516025a02bc6e10d72184423a80570ef213043bd92b70c6602dc493477b832e0024025879b0f321e5c1f083d7051638041318b130e0a2c423bcc6b908ea182c26b86e10ef1043602586f90dfa0432346c7990f2e2c243828b0a84073b5c1638ea4819f2334407800900ee1bec72d40578c16135c46680cf101e230c02b800900961e6c1f083cf123a1a340cb82031cfe351c16084c70ef51a36468891100961e643cb83e107ae1de43468689161631941458651157a073c3848b6e923b00243cd891d124e01dc91f8e50924f012c3cd87990f2e080c915491d8012012c48e82031cfe1de42638d468ef31e6c3cc8778923b1e6c3cc879700ee394437084c118be3184600870f07fa312a488c4c31ab523463cd87990dc213043bcc77918bd2336466880e90f71b842608c00819f015c4618611009612b430a864d08da203c00488cd019e1bec17d40cf80961e6c3cc879707c20f5c5fb8bfb17f221ec388865115e6033c5b348cd801201dc72a48c38096224e765804b0df63b4243dc79b0f2e) (ReplayFast.packedGroup 6 0xa2c02b804700023284075809b09ae1b6c3fc81f70579015e1eb83e100960a2c3cc87971da6383c7338e510912098c57f808315f9011e02e862d07ae0f8402581850516043402f86110c5612b402180570912011c200805f114d011e023879b0f2e182c26b86e30bfe06640a9819680af017431683d707c2012c0c2828b021a017c315860b07ba0f3c6fe8e6b1c82098c02b84d71cba13043464185821a01743158009265a015c004805f0c22012c31584ad0912011c0c28ee10f06244a0c2c8ef00110436025810c81071c44387892280bb012c041863300ba067475a405d8072020c0eb805f0c224adc319804b0f361e5c99681851d9639ac370848900ba0774620418580961bec0b186e11da1058e3cd87990f2e06145bf87091931020e01c83e107ba091c125801f009618d400688c2807306a40b18039265a1b8404181d111e61224315805791de39aa01cc0570072017c3cb860b03be07b426e8c2e83db017c025861107fe12b20efc79b0f3219dc99681a902c61b84479808282c7015c01c805f0f361e5c30584dd18c1015e01c80830352015c02f804b0f361e643088163095a074431a867703be01740f681fb187e30ac2138c370e3e1c1476e41fb80be12249118cdc83db010c3cd87990c2a184439682c7084e149c62f8c2b189612243878e6a83bf1a2402f8611009612b444e8046830f017c0c382c7083d061e02f921882c7058c02e818703bb1d6477041878352020c3b588d2830b1e6c3cc82aa82c718ac04181a9265a1b84479403983524cb40e884c7007218ac0b186e11aa5058e0b180390c564cb40e884c7096a020c02b879b0f3234dc6a98d5f03be100c23081ed1971058e01c932d0f9212d4041861d008602144878401080e214a01cc04b00ae00e431a415384c62bea01cc05f0c22012c25681d1010606a4996864d0072077426384b9098a017c308804b095a1e6c0b18153155e2b04244935682c7017402f8611009612b43cd879902c6122461f8185030d058e735876b1ce1054e3cd86150c22182c0a98c33091221320a9c79b0f321e342dc9357091230fc0b183490ace32bc5b640398f9212d4021879b0f321e5c01c80850d76243c64c8c41263a122423b8e6b191e054c18e41ed84422e7c56841df80861004487888a83bb1aec3e641d180be020c0dbce99033f1bf437c8e8d058e3a6a0cbc0091c8e13040cb41999c061304700408380ae0f5c1f0804b00120a2c02f860b09ae06a499683cf0106380c7238e9f04c61fe432982bc8107015c1eb83e10096002414581a9265a1e6c3cb819f09824ce40cb8e0104c6020c01c86bb1625020e02f81a9265a020c0cc8492833f015c1eb83e100960024145805f0c16135c0d4932d0c22067c44a84850f9e1a3c3b586e3095a10341ff84090e3a1e020cfc00907c20f741eb83cf00ee067c0cb80a9121906a6025805f1d22043608680090f0904f6013820c821b012c0868eca80af012c02f86330c5a015c765810d00963ad474886150c16135c23688470e39015e02f8611256e18b4319932d0f361e6402b8e991d1e1b8409e81a90d1e1c143868b1103ba2df20d4ce8f1d32397c3cd87990f2e18543088c9910c61ce42368e9b058e3a34293850518e504f63cd8799245204f202bc62d0c664cb402b819d9d7a398c24488c700be184495b862d1d7a1e643cb860b09ae124c61787051859015e319805f0f361e643cb86110c161b840ce84891cd6015c0d48c990e7233741638e611ce216942c68c8e835312243198e6b00be1dac17d419d8dc2017402f8611256e18b431980430f361e643c68615027a30fc55783490caa2fdc2368185195e061c61985670b721c6c76e81b70e5a225c8f48c2b0bc612e443041878c2a184429382c70f5506163cd87992451058e3cd8799187e1c3c619413d8f361e643cb8c4115621944622411582ee027a075c3e107ba008445740bf8d160b2a042c0390f361e5c14c8b4480bf017c04280bf0745038e007817701f102fe3818085810a017c4c740918046082a042c05f119e038a02fc04b1126187402586150c22017c0c38091010902de10b810e810b02dc04286e1009607443cb83e107ae0f3c1b980bf01d60454145813d1b96370c13181851bd504f637d9206822b18b45c240eb83be37ca05fc05f0ec204f2042c05f030e02dc0e8808507ae0f3c05f837301d611e408a8761030e02fc09ec1491be5045602e804b0f361e643cb861507c20f5c5f68beb178e1a3c577828b03a618cc31681dd16ca1c447708ebd0f06292476e82c708d903ae08a83cf03a20f5c0c380bf06e6017405b86b90f360f8416388c1058203ac15188c51656058c5a94115816e1ae4042860b09bd02fe30e804b0c2a1844048c5a3036a056c1f98409022a12ca02fc05f0c160f3c09e81a9017e06b40e880910f361e5c53783d7079e0dcc6f9875d147502fe09e81d1016e1ae4025879707c20f5c05f80911be6372c0ce862d1bd60a2c6e1876b04c6280a05fc05f0c1602fa0d4c13d03a202dc35c808500be182c1e7805d00721a240238479035a017401c8689008e1a2c02583e107ae2814145828f012a18b40ad819c827b074402f804b0c160f841eb83cf027a06a41b981ed00ba00e43458203140907b60e8805f079e0f5c09e83730c1606a43cb81df03da0f3c1eb83730f2e)) (q (ReplayFast.packedGroup 6 0x168c3ffcdf10df637a23fcd26703911f363e68dd88fbf37442268cbe8fa31f4403b80711a791f46722806f1a91115e0dc81bd08ad1f3e30686130b561f3c18e8e590df6394a3e7c0771d3a1bec74b47cd8b463abc37d8ea68f930f6c1ef824b003e091a3ddc363018107461db83b903a205d23dcc3830ee51ed630b860d0c8e19242af47ad837e06f4108802d00c632ca3d5c0d501a6058a3d1c355069a08323cdc01125091e661b480848f2f05643c6c5c909d91e2e1788291870a0bd2146c28d07a60a423c2c629107d1e061ec83d1069a079c0f08631051d07d61a782d903ea09220d2c01d024d046e08d82f5034a0ebc0d5854d0f01046e1d9811b03561e062f683e28eff127c421477b8af215c421545478e6a1cbc2a382c48ef317242d4476d85060a1404247618c8e189a19ac023066a083a3a2c74510651d7e1a0848b8bd6137a115c22b0016007c316863d104a079c245820d07620d34004475384f6096a0eac00103aa082a2b5c63d045a18b41ac83530ad6079a329c27b04b2096c0cf86528e830b6c065473f84f609f4259473d8c0e12ca180c57f0af60c02391c68307620eac12e4611803218cc341861103d2079412d83850cb51b8e34186e309011c8636986dd0e3b0b7437b47098bd2022c2b9857106011c1605f85ef060215c404546e3803218cc3d1834110ca15e42f586db8b86022a364c68309024a5c200931d082f17a420b46af8be22162329c01104f6213c2f2865303d11a3614a82588cab000412d825903ca07a430883850ca9194e1c286528cc71a0412c465b8d060f8412c8655875a194e16c80848c33174c27646158b9e13b2308c1e906aa0792305c00b047a079a2ffc45507ed179613d8011109e0d540f445e187c60fcc2b8855e8583009c16045d58b96022a0bdc30f02f517462ab81248b7308b431e81e50ad700041064567804e4c72289c72f0e6a15d416244ff8712025a27ec73d106513ee22683f6898b192442f44b9825600da163c2c70cb1124e2f585ef07c5121612e838704b111de15682e304b1110e11b888c883f1a0432186dc882f15cc0c2440f86a60b12206c2810bba027404d838902aa003c0c044078d061016324802704ba082c12c83ab069e0f721f2c25d07ba096208dc3b3023617c40d643e18d06096a1eec2df070e02121ebc51107f10f3e116863d0ce50e8e21384d8863706fc0de801f06350e466e281651ae50c6e005831a86c306e40de87b8863b06e40dd837102b10c6e115805885f700540dd81bd254d0b8600b80f285a71abc35883910ba20a5a165c6cd05ba120a163d26d10d50b06324840085570424212875310790a8e2b882998bde022a137d1f7241a108c39181f084a30b6c12c42058e522062101c57109f215720fdc553087d07de1ad92c082e71704301928b25be1d540b9836104dd07b6341825d04b20e1c170829283bf12743a041dd843e196443681f083b307640ee86270cb61b2c24141dd8d321b2423f41d98d42197c37b417b82f6074e00780f083a32e4409641b78b060b120d4c4a91029067e12c83ad04b506762e783f2833317142e583f2832f027c04c82e101990026004883a830f002440541858012144a05fc009063502a600492ea8117002430c408580120f9202fc27704b1015e24384b50901012e01c8a6a8087050c4e6400980961e64021885d0e5e0c4c3b087030df6017c1f580090f6a189c93a867f0d06022c7548e551c723b4c163829f1d0607cc05487f3096a201c04280bf049d012e02b8ec500963b4402f83eb0012010c3cd87990f2e1eb477187b50c4e38fc93a867f0d063b6c72d86e1053e2d6420b8b5680af0024021879b0f3219bc3368211088a233c74487ad1dc61ed4396872f00ae38fa0b1c7ff07f1054e24f81a08223179c1d49314821b179c1d480d681d7275c52581411789033e4ca8a01028e27fa02fc05f119e033a05dc5c102e9020e00c81e480bf033c02f82c710b9017e38183a280bb0f9c27d40578a5e0c4c087404f93e62a140808966808f1fb41fc403997ce05044f4400980be203c023876d00be18743088009256e004413d805704b5002630e879b008600e43b680090da61e640278083000210d402b872d00b9020e30e879b008600e436a876d11860814023800f009e02ec04182f2817718441eb825106e2060404e408387ba011c461800f0175017601c876d022200241ee83cf0f160cec17a4057808e1db4004861d0f36010c01c86d50c3e094404d8baf26cd013e30e879b008600e43b680090da6017c02587990c2212b4204804f086a1cb421f88f6809f017c308804b095a10344614047a5961bec0358d268073011c01c8663009e49dc0ec88c280ab0cec178404f808e00e433181ed00960f841ee83d70496013c02a80570516017404d86da80bb017c1eb83e10096015c145805d2659015e023803907ba0f84331824b009600242308634808f00e402f804b07c20f5c023805703a60a2c0db800880af015c0048047030d015e02f804b008e3a4474a803900ae18b40eb8e991d1e1b840b1405780be011c02b8e4680bb182c1f083cf09ba0b043fc40578096017c0238e911c06098c01c82111d3207243f38807033e017c74a860b09ae225412787611d3d011e01c821100be012c308860b07c20f5c1e7805d0c5618b4256810d030a) (q (ReplayFast.packedGroup 6 0xf7c430865d0c0a22a4400928b03864d6c05d8a3b0dee23cc33289f514620b441a38914817700e40dc81bb016226642db81bf11ea243c409861707b60f5430986df05aa054415082c5054a010c326863909961a243458a33019e089451b80bb14360d0c40f891500f2066c51840bb837206ec4cc8383037e23d41ed83d506ca01e405d80c701a200b418881cf13e90d961ea861307be0a4c259862d039e0ff43384225837206fc47a81bb13320f541ef80d50e2a158450d8079052607040e789f5005a0d1c1124151837206ec4cc83d50c261ee4060c2a1147d02c60a58039837206ec0588a39125206ec05889c7037228e41ef815117c611fc1b280390706170435c81bd12f603045f2856f06960e6c0df8925102606bc05c85e70eea22cc45a88610112139c1648bcd0d9a2ca20a8c1bd016225ec0608be5073606ec4e381bf124a06e451c81af07aa184c490811185aa15bc1a583830222064c0c8818d078a1f54167890c82230e0c2e084f105aa15bc1a580d70c0a063c0c581c30a7e05940a840c1873602c40de897b0376271c0df8925037228e4409861707b606bc1ea861301820d1c54988f317c602e427882a1054a07dc01c8719177a17042b68110873702c40dc8a3903760f54309879112410306058892d124e0e6c0de897b0376271c0df8925037228e4409861707b606bc1ea861307be0f1497e80c10faa180430180ef177a22c4549802d05420b1401c864d0cca1704265822517c60704278868b018e2bb403c8292916302c44968927073622c2496c1b9147206ec494c3a90171249e0dd80b1138e06e451c83d50c260e0c490c2a1007122c60de897b0376271c0df89250c2e06bc1e2860103ee2ef2300c2cf0faa15b448a439b837e249416882d5152623cc5f140b1902606fc0dc81af037623dc1cd814106ee23ec05885f70c0215b42b78a4514d20ee405c87a70f76022416882d513f2247453347bb8c2e06e41a381f713f11e9e30b83db116a1ddc38c82a4877306e40dd87a6816306e41cd8141102606ec05889f9077202e23a5c34705a200b41e2874b0faa22c21dcc8f7068e06fc0dc814111f60b440168377035e0f7c3c7839d0e9602241e28165116a1f5406385f909e21dd453386b908fd02c60dc839b028206fc47d88f7102606bc0dd83d50c261eec05883b9067e0d2c5148a6911e6299c27880b9123e1c643948a5f0bbe1ddc4598861054223fa48fc617103102c60dc81bb01621e9e1ce80b886cb0f5430982a081630e6c0a087bb037e06e447d8813035e06ec1ea861307be02c416482d51422299c23f891d0d721b345228a53017213bc2f182a10eea23fc3d340b1873605043dd81bf037223ec1bb88f70c2e06bc06083c506c61f5448a8a45016207dc53440b1873605040dc88f7037e23ec0d787bb06ee03041b183c50faa2454522891d14ce02c4948808911560f5430982a107360ddc0a08813037206ec1ea83df11fe29ac26587730e221a2c51080cf039e0a2c1268364923b0f7c33486f6922b00bc27788eb826222c60b280c68f7706e43ca879314ce23cc534439b83760f54309839b054227a23a5c02d05a21eec098439b837206ec4d2839b11ee0de448a89e7069615bc3c881bb037e23ac0dc89a5102606bc1ef8ecf0172179c3a5864d0dee279416a86e110451d2e0dc81bb134a179c3c881bf11d606bc45889e505aa13c404480d711321dbc3a548b1837206ec4d285e70f2206fc47581af07be11fc35c8775116222cc45a92e301121d2c164876f1376218436684e713b5245647b861707b60b144098ecf037606fc47581b9134a24544f286890d1603ac4da891d19d600bc01689d10cd626ba48ec1bf0c2606f448e891f0cd611ac9388058923f06fc1ea83df037a018c02d824115cd247600e8d67031236f248ac1bb037e23ac0de88f30cca26bc031802d19d5244e0df81b911ea0b5451d4911837206ec51e81431395010e0dc81bb0085243e0dc81bb037a254c0a1895a921b14fc0b2812c9213279c0a08a6891ff05042e08a6a91ef06e40dd81bd12be05044aa48f387be199c37b4813837206ec05c861307aa0a8447788d3102523be0dc81bb0ed21d7402548d3837206ec3ad8043808628fa468c1bf03760f541ef829300260262246cdd519f612346f048cf86620bd2466c34d0675231e16b8292918b17240c048c386d20bca460c36705e522f61ab80e70afa04ea457c6810dad206e065881b0199229e3418480812b025430c48a186b20b1244ec49d0681226e99a84171061225618382f291270034209488b8da21f9243fc46111fd21f61b8884890ef0dc41f048758b460f8a3e3c0130f8d21b6179834d05e9218e24f83448cab19f43188654854706641f182a307e5217e28c849490bb19fc1e14859865a0bd242ac1df0bd60d02429c6390fc1213613581c8902b211c18e8814908f211c032806d19f5211e67780671a61210e68e80691ca520fe3818d66902b2054683806f19dd20ee0dc81bd1746298407f898a906f06e40de8ba914ca03fc4c64825823e048c01285588f9b20943e686fd1aba0c740368de8904b1f3437e8e5300de357240ac06900ca34f2407c6130fc2189c31484b29017185c0df81bd00b2018c006846c8f9f111402d47cd90161f3c6a6806d0f99202e405806d1ace1bec6ae480b8f9e) (ReplayFast.packedGroup 6 0x50447d81af10c213c43bb853f0e321232053c1bf03720574052814111f60ddc47b80390d0e185c0d781bb0bf6022497e83c50de61bd459288ab25160b3c3008a4501aa1d2c05380c301ae23fc2df81690b7603ac0988a5b0d4600ac1fe853f08e6193407d40c382ba02940a081b9148a0ddc01c86870bea030c373853f022206fc0dc815d014a050447d837711ee00e434381bb0d4a1a8c0678a4b00fa09c40fc87ab0931030e0dc815d014a050430681bb0d72133c52984df084e297c2ef80b8814f06bc052837725fa035404488ab0bf616540df81b902ba050447d80390d0e06ec05380c30bea01f403f80cf01d61aac088c04b01621d5206ac1bf03720574052814111f60ddc01c8687037613ac27880eb0a7e1a8c353804b019e01f40b940a78bf6035c2ca816d018502960de897b02ea0edc3c981bf124a06e451c815d035e0f5430980a517c6044406a40a5837228e40ae81bb125205d41db8793025a029c0b581bf124a00e434381af0376064c04480a511562bb403e8d1d013a1a8c02585c10ead064e0de897b02ea0edc2b78793014e05ac0df8925037228e40ae80390d0e06bc0dd82cd15da0dec353804b178a02e42e0875709d6179c4654175825a029c0b581bf124a06f44bd815d00721a1c30b83db035e24b465882c50c9a03ec5f1839f0cca2a4c031802d19c504b60de897b06960edc1a38a930782185c1ed83d50c260e7c5f182970706012a053c3d50c26029c06ac29717cd029e0df8925014e2bb403e82cd037a25ec0dc8a3902ba170409683b70ade0d2c06a80d10efa062c0e840d5825a0edc3878bd70e222d8c0de897b069603540df8925014e2bb403e82cd02d6057401c86870c2e0f6c1ea8613062214b40e083fd04e22ef4300880c825b06fc49280a715da0b341c18be30f2205ac0de897b02ba185c1ed81af058a24b41cf866515262ef41a38601078903560df8925014e2bb4166838317c601f40de897b0c2e0f6c0dd8bc5013a03541db82c5073e19943d68a9281ab06fc49284eb014e2bb403e82cd02d606f44bd81b91472057430b83db07aa184c388870f0ade0d2c5b18bd701aa0344188852d03820fbc96840d58b821e443be81930d81029e0b581bf124a06f44bd81b91472057401c861707b60f541bd804b0f22170405283c105a20b545498be3073e1a9c1db8bc50e2215bc275807f16c6073c18880d102ea1b043eb818d06c604b2052c37b009617040df8925037228e401c86870c1a0e0c5f186a7178a13ac03f80d50b2a1bd40618497014a029c23a8b29179a1b3426e40d5837e249401c837b00960e0c5f186a7178a01fc34c86a10f2205ac0de897b117e185c1ed81af07aa184c1ef87d905fa207c06880d516c60c445eb827d039e076c143852d0a56341c549841504460d1c0ec8d030bf60a6c59443838b821e440df8925037a25ec0dc8a3902ba00e4343861707b606bc0dd811109e20edc162892d0c9a14e44418885164a1f5427a8a9303ee2ef405c856d0bce19d21bdc3d50c260a5a0b5c15d00720ef41df837f02d60dec0b3838315da2d8c5f386a517c615a40df892509e206f44bd80390d0e185c06387430faa15bc44183b70dd61934450456995da00e434d8b63037e24940de897b117e0f6c1ef802b005a00bc5498bbd039e4c0c12540fb85aa13c407d456189e21e1c29c453f837206ec4f2814114cd12360dc81bb02ba02e430b83db057e23dc01c81bf037a1bb4333866500c614fc246802d006624aa29fc1b9037626bc0a089f889eb00b41a380c702d60222246cceb19ce1e0c66f43bb8cf24a621dbc15d076e2f92025c15d037206ec02543b7837206ec484439b82ba06e40dd8b87144a050c4df43658c6e1f821a1cded0dfe37c215ec6790f0905760dc81bb02ba1ffa112c3df079a1b2c241863d0579088e1f682f50c4e0f8c19787b4836719ec2528340833701bc69840c18e0620a201cc1bb0372057401c87fe81771c046f640b39baa37840df81bb090e1234244809d097a23446e640b181621d8c3ae8a6c816302cc51c40398162053c01c40b18072204c0df81b9035e06ec1ea861307be243c058899911ea030405d89110696066c2fc84f109ce28ec51a847f0d9a0a8435c80b91412010c1d382c90706208a0cdc039121e02ec488856f069603040dc81bb016226642db81bf11ea204c0d783df0172176443086051166070c9ad819b08fe1ae43ba83bb122a03bc518802d123a27d20cdc039121e02ec488856f035e06e40dd80b1133216dc06080b90bb22184454889711660d2c40983d50c2606cc0cd86b90eea1d1c15083b70e721dcc02141b38e361d220cdc1b9037e02c447a8039121e06ec4cc80bb122215bc06085b7035e02e42ec8a3b10c2204c1ea8613054206e40dd80b9008606cc3708ed881df4d6c0e188ea817703040dc80b1007206ec11280ef017605462ec80b8818306e405883d50c261e4406040ef837202c40dd8039121e185c1ed85690ada28dc51880b903360b140a88913037228ec11281bf11ea0f7c1e6864d0cd627d40168347018e1edc3ea80ef1106088c27a81eb0d721af41618a08833706e40df88f503762664309807900fe066c519415187be0542112c1b9037e23d41ef84f109de28ec51881518cca1bda05dc039037206ec05889990b6e06fc47a890f035e)))) (q (q (ReplayFast.packedGroup 6 0x33a0fbc3e70e11076e1f3870483b3101426241d1869e1e020e7c49d10a906de00392488353101c26241938cf622720c8c46710bd063e13e8654822b003c08a41898bd2080a0bac62d0b7105ce31683ce82db0ad420f416b86e205820aec3ed114505463418340807318c401c4095872602520a7c57b114105360128456829719242b341498c621e6a0a3c64910a1050618d822a826315fc0fb412f86ba06da096c3e7060104462ba820481f718bc0d440ef8d060972075c63310c903560118324819f19f413e81e303d2002c12c81f505e1031e22a83f88187173415040b987d24b0a058c3850621029e26682a9111d02962d786070b59020615492430d8e01fe29b87f280970ccc17840438b8e0a5a01cc011050e0792016c1b90376057405c807f02ba012c0168147037206f40dd814d129e0d2c2b781bf11c21e4c01c8687035e1da42ec839d008626a42da83790eaa22a44558861011213ac27882cd133a269c35380ce808700b41ce804b0bb21da403f815d028e06e40de81bb029a253c1a581bf11c21e4c01c86870c2e06bc02185b30b6226744d086a30d56269c06782d506ea03ec044864d0c9e22d44cd87750eee0ff435d871f08da267c21389a2808700e40ae804b005a051c0a68043073a17643b4807f037206f40dd894f0ade1e4c0d78623115a2022021c1bb037e06e447084eb09e2267435189a6805b01fc0ae804b121e0d2c2b78793007206fc0d781bb0186176c0a188e50102272416a84f1016226cc01680a70b6a16cc02186ab138900b60dd804b02ba030c0a180b1136606fc4728081139222dc2ed807f121e15bc3c980390d0e185c1ed81af07be00ac016802f135a270c06380430d361aac4e285b30ac2193405240c78096057406181430376243c0df88e5005a26b401580b1136602044e484f105aa176c03f834b0ade1e4c01c868707b606bc1ef85b50ac2181406a864d0112092c1be81cf137902c60ae804b016216d41bd8042816306fc0dd804b02ba030c0a188e50102272427882d5121e0f5430980c70161035603f815d0096243c2b781bf0376030c0a188e50102272427887930bb606bc30281c300721a1c2b0864d069603ac4d682d5031e0e941d080c513720e6c01581f4818f01fc2b781af0f260d2c0ae81b903760e0408680b8810306ec025815d0186050c2ed807f121e15bc3c980390d0e06e40d78111025a26b406a86050cea21840e1935b0dea22a406389b30102271435180ef025e010a063c111037e06ec472890f069615bc34383db07aa0f7c35280430a2a26f40e7831101a204c4015802f049619a44e14081837e06ec4728617059a02040638499005600bc1f789c30cd211ca077c1110d0e06ec35386a3136e1d5402140d5809605740618143037606fc472807f121e0d2c3c98039037213ac4e286a713660b3405c83a901de0352096c03902ba012c0a18111037e06ec47285db00fe243c1a5856f0f2606e40d780eb09d627143518043025a04be3ad80b8825b050c0dd81bf11ca06bc48785db022203ac27589c50d46010c35389b7005a0b4434380d50eaa062c4528363025d04460dd85b50b66010c35189c481d700b416880a7814e18140e180c481ab06fc0dd88e50d0e06bc2fe84eb138a1a9c35189b7008602244558754818701fc0ae804b121e0d2c2b780390c2e06fc0dc81bb0c2623d44cc85b701aa27d401680b9018603bc27584f1146628ec35380cf06fe01f469284e9099212a42c58a3681ab06e40df88f502ba00e40dd80d512260b3406786a7146613ac06140d5809606e40dd89990b6e06fc47a807f02ba243c1a5856f0f2600e434381af017217640758a3101aa03bc06184eb09e2139c5198a3b146a1a9c35182cb019e010c504837f0eaa0e9c42540c382ba012c0dc81bb017203bc2ec89990b6e01fc487856f0f2600e434381af07aa184c43088a9018503be1ea8613052e234a06ac1b9037e23d40d7864d0cd20352075c02f09de03bc30240d58ac228ea061c4cb01630a5c021407f8096057401c86870c2e0f6c0df81b9035e06ec0de80b1028616dc0a388f512b628f403f81f7058a0e7c518864d018628ec2b687950a72220c0a8886080ff012c0ae80b1028606e40a389f502ba012c0588147037a06e40a1895b037e23d401682d1147a22e401c86870c2e0f6c0dd82a5058a18e406180d5018e01e403e807f019e28cc34e880e81ab06e40df88f507b6185c16280c30c9a06f44ad802d05a20d1c30987b70faa0d8c37888830b121bac51b8a3b0cca28c42b6845b262604c2061c4f109de28ec3328a308163057402580b1037206ec0a589988163012c0a7815c814f06240c885d7025d0296238824904961924440404b8376012c4e3815d037205244d2404b82ba029402580b10772029a058c1bf03720574052814111f600e40dd87950f2214fc53586a30d4a292c04e807f1945012e0df81b902ba02940a088fb05aa14fc01c81bb059a033c3538a4b00fe1a9402586a10d320b2450888bb016234942ee82250c4d029e0dc815d014a05041bb88f7035e06ec1ea8613014e17dc2b7856d076e29143dd80b901121e9c14b88ee814f06e40ae80a5028223dc01c86870376029c19f834b14520edc05c837b009623fc47784cb1152227c45680c30bbe297c394891e818706fc0dc815d014a) (q (ReplayFast.packedGroup 6 0x1bf445148ad8c8a189a455c52d07e5149601686170c1a06e41ea83cd0a4922a6454819b8f9a185c30681b9030e01cc0cd48a98c2e18340dc8d3d0f9a01b40c38dc8914b1f341e148a39c9201cc6ec489f9d0a1be47404525830e0dca291c5230a4a022a2e8c0250ba11bce31686f2913b0b7c124489b88c2117c12448878b9614aa442c30305e104de428813685230cc41488346877b191c1de488387c60fcc2b885ef0abd21962af837690bf15ec21f4855841a0b6410748518aee15f421f40e78afa039a425d1ef0f0e20e62ba88a0904718b49a5481f876604940d346cb803a047a2c6c58d217e1b2c8d1458d8b1a46c42c990c08b1b163c2c690c6902718c40f2480f87560cea406c63303c9202618482f290030dc419e82f30012096a3ffc27b04ad1ff6139823903c91fe62e7852a8fb30bac1f980ed02bd1f5e1c784ec8fab0e3c30a417d878a022c14d817c880f187420388c08f770c8c18282f081ef140c07b418381e203dc2e781828f7346ec3dbc6fd23911ed631d8626856f085c93542b1856208c410440e781ce04da157c2b7055d1eb6341836d25891eae1e083f28f4f0064987479b87c615342a5833a8ebb0cfc3ae47998b8a11e42d547958d0609623c9c30306460bc23c8c1fb0aa60ccc02581a50f1322f4091477d8efa02920eac2ad03a91e1e19886470e691e16012834a8f030bd446682f287270e4c0ac477d8b521714453477782b20ecc17a41d5844e075212ec2930cfa09720c0c5cf03011da6104862104b1075613987690c4218740ea477580460cbc103477386e2095a174c2e901951da613982ad04b11d8e1d882dd0109036e09580da8547188415183408ebb15c414c475b8b8615c42f4808a8eaf4bcc20c841707e5175697984150ae217523aac49f08291d2e38190308e8f1c0c7dc4301842e1ff418081ee816f113405b44cb8c86132a11ec01504790dd6340837488cb01c423241cf8cf6073a3a2c00d0f110b5631d82d4859f1914167436180460d823a1c3b50585118e23181848e7305dc0ac471587d60012157c2af01091c465aa80c68e1f12cc1a2470984321a821c1c4d3266907560f181d503c908de31e823707051c161f488fc8deb4a8c30781828de7090400581e68acf4be441c8420861b112c186926d0fda159a1dcc2f707711bc62258219021d1bb62b887328dd744b4340913e8dcf1b9c87c868322251b9e33e867b21e50b9e33982e708fd1b4e33d867f08fd0c363f587f706191b3631c81a28d9716448d4455b8fc6156a363c2e501991a8e33d86a28d8301a479f41078256041a35dc0691e651aae03a806d201d1a9686480711fa11a8e268808b0942166c1a046a1a68207222fdc5fb0d371c0c380918a8d33439c38086008d2b188c38090948d1b1bf48b5430d84320c320ecc2b50d020762344c179032d19d613d81e88cd746ec37f91b88cd30dac13f82568ccb1e8c004465d8d02194a32ac07700e23fda327c33f08790d2e33f834a8c47421437f908689e313c48ec46038dfe476a300d0d10bfb1bfc86945fba2ea1bfc8bb45f9a2ee1bec8b944ef89de17de37c86ff23b917d68dd86fb236d177e24388a68aaf186c2ab87328bbb1b4432b45db922e028e0518a1e8bb345f431491788baf40a431490248b9b222c40845c1898e46aa2dfc0671e6516ee1e1848108f20b0420b814a8b73087c0f745b78e6a103c396407f8dc201fa2dad09b0c5a4352267c44b099d16ce0368f5e8b63435431490da8b5f01947e545ad84321fe4444459584d64ca21c9c39304b5162e17186f68b13141c2828f488b033d3c3178f528adf09240f0456d8df641222a3c44d0a8d15a6225883d1066159e21080570fa5158639b8658861b07241808888847b08f418681e08ab70bdc0e54547910e13ea29fc20b041e0d3c125453985f2144406d874507f5145637f91ae89d346c437d91ac877f088427483bf10f113f637f919a80ff1b1403f888889eb1bec8cc44ef89de477a278c6fb23a913be37d91da89d708840958455018e13f401b44e988a6088425c44e788960fe49b284cf8a6a108a265c2b5041d13262b885288957181c307855a8933025c04d85d30301125e255808a891b17ac433446580ee01d47e6445b82ee03ca22bc61f11b1107e30e836d05ea0ec412e440786ce0e3412d4405878612042f485c50b510ff60668096879f0d5c2bb92a282c711541108162878b06ec0df8096878315c429643bf8e4a1faa1dec33104110ee610881ca83630e341c283e0821b06c408643b7839a1a5437287e682fb05f404f43a182aa0e821d2c61b073d0e861c48180873f15043bd843e873b0e2c14b429985320f0a1cdc6070c1214b21c1c01f04190e0600f823304190dde21f837707c50dfe1da81ac86fb003c28f817d01f10dee0de81bb01e10de616d80cc86ef170c29641c78b8e071a1bac2b509090d8e30d872e8697134c1e1889b09010d1e19882f081c30384031433f8b86172c1a043258c3a186c32f86d28637112c211430184be1a32151c2a307850bf61fd936508490b56010846508550b461b882f2859f155c166c02508550b263a68676858b113410b81628537128c045427190ae149a115d2a30b0215dc21d422580e63f42111c0f1255203e2102c275055e0962086c78f0219080e1d5879883f319142a340cf8c62) (ReplayFast.packedGroup 6 0x20a4669402f8056016422288e1063a00bc6f68ce71166001c018c0671a4100be0158059088a238418e86ff19d622cc0038d250dfe019c6f8402b80b20d84470831d0c1a06fc0dc81bb0c2606f405d8dc5005600c4019816711aa235c0a6802f0286388c1c888dd089a340c70f850f0b5500ae1b080bb00561424017c05906c205341708144805701641ef836107b600ac09f8245035e238418e80bb1b8a0e446818169005e02d20b4c059035e0d84470831d1b8a18340df81b90376184c0de8957028625ac2d485ab029a143c0a2ce23089a387a09fc36111c20c7405d8dc5037e06ec25e80671a0502ee09f80bb005601641b088e1063a18340df83df079a06f40a68dd10fbe114c6e68ddd1a620d946f284df05861334154896d005e242a05dc13f00560164470831d0c2e18340dc81bd028a37443ef84531b9a3774698862b0176209436680711ba902ee470831d1bb20ccc05d414591c20c746ec8059088a0b3c05d413f805601640dc81bd028a05340b38169035e04fc017826c835f06fc0dd81bd11c600bc4a84169804a0fa402c844506c2238430683db07be0914124863b0c5a10040d186270d02137209fc145029a059c0dc81bd004a047c015836111c20c7430683db037e184c1ef8169027e23b4122824903820bec31d862d0b5200b447d82eb11e2068c0698d7f0b1e130a0b4c1bf037206f409f88d682cf0164470831d0c1a06fc0dc81bb0c2606f4018803311aa235c0a185a911b9051602c88e1063a18340df81b90376184c0de8145057a00c410e8033043e086c46a88d7028623742d488df0bce0ea40b38dff097a0bec46841678f1e01640d7844d08a2113c0b381c503721e446bb8d9707ea1e0c6c9416782d2059c06b42bd87b600ac1b083df097e091447081bf037612f415e44bf816a01640dc81bb037a00bc4a8826d827e255a0a2c02b00b20d841ed81bb07be06f40e08217048a1f3405a802f12a205144b540b58f9a06fc0dd88e3028a241202cc059016a238418e869c816b238418e8025116e02d46f6806d1ac102d6470814d063a02d43808dd8816b053438088a480b302d40368058838b0bec1708dfa80b306e40de80590626047c00086cb196e0d8469c81230a5e108c41a87e305e20bdc47081bf0376205425e83c5038a34d202cc05906c21e943d040598a660164297826d097d130e70282fb1b0112fe6a687cd07c5016602c810f042e238418e81bf037609b44608d3487eb23841708d8d1b0a0d96340836480b309b465b8059000e205215ec31d108d01660de81b9003a0484297836100b234e2136c06d016b14cc1b0841b11c20c740dc81bd1b8a37641f680b5197e00743658121062614bc3e7810f084601646e68211106a34c4003880b2442029c67d83f71bca124415e8de0816b14cc470831d1bb20fb420d81bf037206ec1ea81bd005615642978123087e0c4c2818d31107e1fdc93687ed084212d42618dd5114e121c25f8df107ea373428781df19f637841368de9016a1dac497483f86c2238418e8dc5086607c492182171bba37946e086811081156621188e1063a34c441e9263106a1f8c1b088e1063a37140df81bb00e2211c6ea84bd0d060c046e045338f4a106c1b088e1063a185c30681bf037206ec0de84f30ab220940908313003a20fc6e28cbf1bda14cc08782171b82230625e88468f4b06e40de87190666048c36587a5118220a63818cea8f4b06e43c888e1063a0f6c1ea83df079a1e9445288288f4b06e43c888e10f4a23cc41a87e3116e000402582f7063a20fc42388e1063a06fc0dd84bd078a37040e2c25f038923ce1b085088f4b06e419981bd0f4a048a477c00125e523ae0df81bb000e0262468cd7b02ca343a31bc8d10c6e38b2472c3c5108d23863e688d3805a06e41e681bb07aa056c1b948d1842e087c70441c5842e0712466c62f0d6922ce0df81bd1165232e0dc81bb02b50b860dd81bd0a420b8222cc49d08b1102e20583f28fc318f43f0449588be125202cc1bf037a016402d8211088a043a3e7c1bf037a003402c805b08d61f3a460cce70aa6334a45bc1b9037a22da43dc3df0906185c238860d09ae352465b8d511ab235546a2845310f522fe29a853d1d5522f6667812b1afd22ee116863d041122e64bb89730e3e25e245bc333023d1f3e1ed81bf07be06f410882490f9e043a39fc8b71ce61cfc73e48b78986133474948b5820604144ac48b3803a016a421c67911011e8671d86f91c6d1cfe26084c71a89149614e85ac8a1338a437e8e368513183430985ab0a49024e14483ef0c261cfc12f8487037206ec04987cd02b6142400388468a130f6c1ea83df079a14242edce110df6385a284c3ef0c2e0f6c0df81b907aa184c284852d06221e840368d711bd20be428885da8f4334a46ae93290a221e82284c1bb037a0dec07982f70a064d8a23cc4cd0849024e23c87cd012511e614483ef0c2614242564093837206ec144815b08f2024c4218cb700da32fa421c487037206ec0ad83eb000a4a5c421843507c622c64588df10e063762458c83f114b01b46a6483f80da20fa451cd3900da3712421c4b50a8e1a766e8806d1a8918de110821f1be911e60dc81bb02b6211a147c63709bd0a26454861307de12bc1ea83df051e1a741448617037206ec452847902b60bec29683f31086))) (q (ReplayFast.packedGroup 6 0x166049804f00320f6c0de81bf0e8a19241ef863b04920f9c0dd861300ba01643e884bd0962001421880ea80bb024c027801907b606f40df87450c920f7c31d82490c82120c1e6805b00560cec02e82c30e2a10e409f817c80bb024c02780190c660f9c02e80b30c4e10e400240b380fa0f6c30b805b009e0c4c15282f50126006431981bd037e1d140dd861307be18840a381e511360924075866d0da61a5c25884bd0511017602780b3004e017404940b382ce19041ed81bd012606fc3a283df062602cc124816482cf0f7c18980b300b60f342418187033605f435e82c302d10596049804f003218cc0f283e70c4e0bd40a3c3d5079a094c1b940b3809e0bec04980190c2e1834309863b08be125421d80eb0a561e641f1404f837a024c0df874500b600ac30b860d07b60f7c059855d028e09140278167038a028a0a3c1650c1a00ac30b805b016615740de8093037e1d141f383df0c92009c0a3814b0fea14fc15a84dd0d064aac10d404f8c1a00ac30b855d037a024c0df874507b60f7c1e6833b048a013c0b3c21d0c56117c0b3421d8c6e335c6608219198905960598164809f028c0dc81bd009d07160e2810502064ac20e2c0a3037206f44b480ff13ed04fe30b83db057e028c09f883716422e9454286bd0ca23ada09fc61707b60afc0dc813f140e28bc51686bd0e3e3b5209fc61707b60afc05181bd020204fc45c89670ca23afa0bec0a3037206f40be88c9107505a605181b9037a05a41b041878146061c719419b814606e40de8837020a040c4b1418786323b520bec0a3037206f441d8105020625820b4c0a3037206f445a416587aa0f341b9821c8167024c17083db07aa0c4402d802b07b60f34178833b00fb009c0e2405b9162016c04983db07aa0f3417087cd005a0f8c1b9807d0e560bc418883cd07aa00b41b981bf0376230203ec02d01260fcc0b283e725360f8c2a7802b05c218341ef86270346246c12984d708fe05a417587290f3e05f40cd802910f600140c3806d0e7e102c059807d19f5066e049800d11c905f604983db07be484a0b4c09307ce00ac1ed83d50e5e0bc40a7831102860064949416581260b841f383db07aa191c19883470c4e0c444258255117502ee31f92d8816b127433d86ac80b7024c1ed81bf03760f541e681bd0c3a18cc31581c500021f240cd850f017602d4170831105e60bc41a383730626096414a81650e8a016c1ff8403114e10fc25a852f1146223c34e416582fa05940b480671b8902d60498633033602ec0e280010c561874015860d07b606ec1ea8613079a06f410e85a904360dcc94b83ff0812096402d80f306220bc419880b50051066e0cd82fe838b211c0c3c09307ce004c1e28563059d05a61ea80930c660f6c1ef83cd02d2176a0b2c0930c560f6c31983df048e0f54309862f054206ec75d8eb31d86377466b8d850ed618dc0b289b082d3024c31983db07aa0c4431780a3037a1c2410c826b02d23624764812b05f225920bec0930c560f6c31983df048e0f5418880a3037a33cc68a8d0319fe347465982f9043204ac4b24169996609ac66d4145828a024a02dc1bf037a018c3e4805a8127053404941678c7600ac30b860d07b60f7c152855d0ce60b540a382448287002c41140c18c5219ec1f5810a8127211c0be80c102d20af404984870146185c3068167028607146b88cbf1b8204ac29c8de882fb05a415e8487014601b40be88470286071469a8cb7025614e46ae417d80da03040b482bd0126185c3068d29108e059e007817c818303043e681868183184c0b386170c1a16ac455860d0c2616ac1b28167057a028c30b81bd0a52030474e8d7f1baa3a2c45e85910a0e2612060c3db07aa0f7c1e68075018237c20b3c61302d212bc15e800f02cd0d963098169095e050c15e418782d2185c30681b90c26061c2574361941e03fc4b742cf837e06ec04c416982d20b3c0cd431d9a92164c6b3419b80da01d46a4416983360c740b4831d033637243e68150863b06e40dd87cd02b60bfe6ea80711a6105a618e81691cb21c0c72442cf8f9a0b3a10dc60d07aa184c1e6821d0b52086a167c15111a50af673786fb1cd1066e034819a80fb06fc0dd893315ee01f44ea419b837206ec0cd87cd00e6056c67d426d8cf24a7205ac3df079a02d210ec02d0c1a06e40dd861302b216a210dc15106e506be15a866282cf06fc0dd821c8287001c10d88ea814700ac6db802b07b606fc0dd83d5014606bc67b816704da12f404c83c50622024c0a18da484db00ac0d788a919ed059e1ed83d505fd05363e688ca80b3006402c87d082870b8413640f58c52246a051c02b01460af467b40a382ce00ac69680f50c2e06e430981431ada14b40e2814d1b3a0be405142bd80ca34b2136c6fd1b5503d601581671b4a06ec0de85030a2203d46b6421d8132086e04983c4838b06fc0dd84bd1151059e01581bf037605146b681af19ee004c0b38099078a367424384a904be0be46d88dbd0ed60eda0d7c02b0dfa36ac03580671b52366c0b4c5a31195059e0dd81bf0a1e12f43e8414d837e06ec0de891711d2034c46d4145802e0dea0a1c00f06f504fe4bb8101174902ee0df81bb07aa0f7c317850f052502d626982c280b309f440940338a4210fa017c7cd005900ae01581b9037a00bc19987910d96) (q (ReplayFast.packedGroup 6 0x8163408204851b0a3416f88168aeb007421f811b0f1101261f3804889571cd439784ab0be215d404546ed8d060392371c04505b60b360cf82c284cb1904166426184ca09841318f388db717bc36e46cb85ca0212004c3ad00111b262e285e901151b1632e8f1904323c2a0a6c6450a9e10ea0a3c59f011504fe09f849b029a051c94b46bd868e0cc4323836a8d5b0bc421f87310e6a18e40a7460f8bd2157c30785aa875f0dc419e83af04b50f7e1ef843e84cb3cb41328fe2849318bc24e81cf0491193e32286830a9e1cb428085970c9d1406268808b0af6125a124c2490a0111ae0d087fb08d6050c3798241011a018c073c35701cd1a9e042818f0d4708e40f0469d86e20d3226ac67f09a91a664199251105647dc34bc1f10cf324c40e546738896204202ec24108d60172332c5a3068a13441f983e3020615c42e7808a825314f418c80a681ef133448182a90fe614dc36240378f5e1f8c9108037025203da1ddc3ed0775135626a87208bc71e3c2f186048cbb3c24881821f21d10ece1d9808484a305f42f4801304a1196e011832f0c6d194e3e99365063517562ea88488ca30864227463786d60bc230bc24505f5184e2ce860702ba0d1433d84b28c23167430383c507c619ec2f7870e881f18a4088885f081d183631582fa83a705dc0e94603892209ac3d483fa80b3016421f45bb8b763c52300c3e307e617ce2a485e78a3a022a2edc0170c66175618585cd897e0bc22ddc6fb1e2516be37c8f128817112c205831a8b4f17cc1bf459385e21ccc25888a08b23102c211458f8ae610fa2c1d24f093e1874240457d8b3e0dea2b0c5610e650cde19b85128acf08c43b44363825e0d8a2aec4cd0acd1566042818f0476079229fc5390c06477229cc7030e02479a299c533233e1c0c8cc45338df61bf48ce4529912a0212291c31f1109143e181800885db0c8418282ec8a130004283c6450a9e0f8c27dc43f09b34c742f585c30ef6022a24ac54f06ed017e33e805e885715fc15242e188be18ec2a7842b0876000424a82e107c5130e1f487b4897f0eac0f481e7069e0592258c57b0dd912be1f38060869b0bcc1a682f4892f0fcc21f85970a86022a231c5a3093e126c29085190116118c246c5f110e9118e0b0815b0712186222cc1b3112217ac252801308b218bc217857909ca022a1a6c34d01de0f843918008827b192409e44518f7e4d9427d444fa682072a21cc49104d60eda081c15b0206057a218c1770f3a040c0ad441788aa08840e5888b0cb1102e297884507f1100e248826b1231077610c81ca80af49b43f6842100ae0fda023c43303ba1fdc389804687ff00041ee42458b4609141f143db8aa20f6a1fac1990959024e04983e287cb0f948408551234d0f962a7855320e905fe0bf80f287bf0f3c07942458c3a168c12243dd82ee065a1edc3e3004a024a1eac5eb0002169c20984d9079b10fc2cb80be878b0f8c122c24507e50f0e0ab811b0f210ebe179886d001100f601e80cc822f045c3e243a98002027a1c9c5eb09b90d7628e83f2820b0d742c192a282070ebc0d641018b96022a07fc10301fe25a4082896681ff03fc0808a84820727dc4ab810313e50e468ac915b0dc245721bdc54b07c50a7e154829f1ffd0dae10788550f460bd41b2c385075a0212105c019004e1924105813d0f4e20341d8829881ef00040e583f905ee03da1b0c62511b10d2e11085cd0f810d2603385ae86870f4c1e3825b04ae1a04161431d9cca07320d5c81f03550bfe1a486510e910bee00b85210535052e0a585eb01150b862f585c3024f146404540598242049c2be805882af1e442a9807d02ae0f8a167c59901150afe2f685f107c504260f987c3021108ce1b58392845f08bc1198084857b17bc12842af887e12341f142a38d321c0c30042a18e023ff214dc29b087d00ae0158800853700ac3ab429980561992144c02b055d094601585d4849300ac291424780561d8a122c02b0eb908760158298843700ac151420380561d6a0fbc02b0f09076e015846283b300ac24b41c5805607620dfc02b0d4506f6015865c837700ac32941b9805616ea0d4c02b0535066e015834a831f00ac3b641878056080a0c2c02b031d05f6015841682d300ac1f241678056196a0b2c02b07b9053601581f6828f00ac0ed41458056184209fc02b0dc503ae01586c881a700ac0d4400980560022065c02b030902fe01580be815300ac054408b8056022a042c02b010902ce87e86fb2201028e03890f2812700ac30d931d0bd610fc1d286da809f00ac027875b0785020e171848280fb0ccc17a405d803220343d3862d01d64bcc35386710cee18e42bd83590549016e065858704a101661a8813a80570534015404f8c7649fa018c6450e5900be3198082805b18bc3b2402b80b600bc44f805b0686183430980310b56016c30b802b005e157c01683e3014622fc0dc81bd00da01644c48a5f009e03fc5d082eb02890166018806d0639013e3068613006216ac016805b0c2e00ac017855f014606e40dd81bd1312297c4f080ff17420bac5bb80d31a5100c602d8093037e06ec287804f006237b2027c6ff0df23b7a017c02f01260f9c027863300b2189c00c81bd037e1d1402d861707b6184c1ef814703ca0a9403e889b049203ac33686d30d2e11fc25886810511) (ReplayFast.packedGroup 6 0x9b233cc4d30cfe028215dc2bb0db9155e2ce875a89fb13f48ce41db83b613d42ab849d2002134c44880651f1913d627a84d310ba16742cb808b0a8210fa27ac4d30c8219fc42b885d067e167404541db89ea134c33f848109a6190433f8679087621742ce81db0e4119e626985410d92217227ac4d30c8219fc27a804f0e4113d627a919c8cb3171443b837102b202540bb84b28caf01b482d4653a1a201b481045d1903a01b485145b18df2407a2c9c6fd1ff5164603780731f9d162610b865c8b03087c32b422b86ae08aa2b9c2170395155e269867f09011416000819a88bf18a41f5826c809f134c22f862b009e23bc401404f8cfe134c027425d87620eac1e583c704ba095a113c2270452021227bd2f3110e105226bc36d0109124e3b685a8879b187424984d709ee0f341f944f7867e15e4045440b80ea01c479543d78c3a186c36a40938042024a1c2c00b04e61a8a121d2dd0485058e37d8fa682970ab4097c367010900de01b87a8808f009c0a540378c3e186c30e8881006e011c37d8f6e808f00dc30f861d0c363ebc4408f6a806f00dc2e88557008e1e843a28f790b021d1c7d380930a9e008421f8ef30a06031a023c0470d52011c3d4862f006e17443268557025e1d147b8861b252a024c284854f004210fc3e0816309ee1cd20b1c2f705f20bc41798f430646088c0aa8868808f00dc2e8864d0f52155c097874508361bf402385731ea2024c2a78021087e3b9c2818504808f00dc2e887a90aae1bf431781630432011c205802101260e1443c87051e890e16010809302c616040e087e523ee241c18982f505e20e143828f4506220f5c1ec931106aa111440d8062808f16040238707018d102e31786fd02c60864326861b1dde153c21f840b0fca47dc48384f78626164a205c1cb05ee0bc4207840a82c703f43a28f77252a024c284854f004210fc7748f2f0a06058c27b82f70f7601b4179822302aa3d6a2c0c82b106647dc92882190cf2241a2b9c7191e9a0ccc3d7404788aa011c20b45578aae1bc47db45578df21bfc7dc450588aa011c0b144f79e823dc42758ee889cf0f1c188426f8b3a165c093843e825f0ccc097403789ee1ccc27b826f0aae141401b86590eee160429a84e706623ec43178f9089cf161c178801f05ee1f04267c72b017b02f43ee40378a0a155c27b826f089615cc7d38fb70eee0cc47aa858709ce133c00f8589106a3bcc11080368ae7155c27b826f0dfa3ea4198858705e2007c17b8eef02c61c1c20b45058aae13dc1378f971f363e5431783311f323e2c2c382f10a0a007c17b81631dd9155e27b86f90e023e9a27bc26f0c3613dc2ab87130b623ebc7cc8fb708961ddc7aa853d0b22194c9b987eb10d6121c281843f07e617a42af88510ae61e1410882211de622343a080628f0b072c0e4865705ee097c36f82f3073a1aca389c4f70df21bc637d8fba8b2349b43f685908aaf13dc3d085570c5e1c4a163c22108a60b1c3ee46bf803e1af227bc26f068e0a4413784f70662186c20f872f0e520d643308085055a0ef227bc4f70c521ca231ac0ed0c2913de3d38f3886371ca41a3426f8d7e09bc18d440b8c361cb2137c5d104de241c3fb926d0fda13dc20584f70ba209bc48387ef0fc61fdc936821903821e8443c86f10c691c4e37c8f908de318bc37d8f928c6b193431a8f472506148421f852f0fba108c37c8ef1088a3ec444985430d9113de2e8826f09ee1e84354c6fd0cb33e343178fa489ef241c3f786a90fc61fdc3f6821908961bc40e583f90cb21c4c27b8fa684df09bc2e8c7850ba216c23c2c5b10c521e22399c78f0f0909be13786bf9ef21bec7be426f8f860c4c178821905ee072c3f2826f06373e6437d8f9c84df47dc0f782950da2483430e861b08960c6c21086590cae14bc25a873704de1b7c35f87330dae3ed23e1c7a10df63ecc3178f928f833bc43178eea8ac314bc2b047b580da3cea3d7c6291ef63d340978f728f533ebc2e8c6fb1f65155e37c8fb0825f174409785568f4f01bc7c1477b84321dec34c883d08151e9610c8319089d1e867d7862f1f1d132e90884890f51000e19887a12536000c26547a1856a187419883bd05e20bd41aa836d02d11e7e18488c28f3b0fcc17a82f302be1f643ea4799848a02ea3c7c6fd0b61024e2a780928f131bec7d647859f4618a47d2450b8a1611241fc45d7800e1c522d8c5b10bad1dee93192510d2d176649881f08b6301bc2ec806d0eda16c23bbc023065e161a3b6c61d083e0eba2c3c61b0c6d15de2bb86c889c309fc1a1408d811a161a023c2f709c2011a1ffc62105571d3c397422f845e2232057c3ff0ac902b61b687bb010902ae0558109015e0aaa055c0ab107a02b421240aba4c602ac0f947458c361d120ffc4cd03fd1dae18f80848487090c04247698cf6189a3b2c70123651d8e80f86fb20451d76253841284970f24125466d86b6144a173c2e70cd90f7e1ef80f88eb7165c04547578e6e19da3aac6450e8b009c39fc34706620daa39ac217089d0e8e2f783a285b70b5c16d84988297170c3bd814a8b9b1734179472b8442072a2bac57505e11ca6198884a8e3f0dbc3bb45398dfa14e205ac62f016902ee1f580ba8e1f004c3aa42b18c7a0ac22f8c00b0ff9110e1b38894820315e4080439d8b8e0e7216fc63d0885))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0cec599033a040a3c7c60702f216640814035825600d23c4c6f920d51e1635891608eff1be483f47778df246923b2c4a9032d1d863cb81608ebb14d4055475b80de45a2192c32502990e4e2a79295092a10fc1c988568eaf18bc2084745819212623a0c5b120411cce380870f8dfa40ba2dfc07500da16fa2c2c62b08ce1c3a1fbc3f707f6111428185848e5714d405e472180ce01b47964057889a015a38ec06f21e91c4e7f386f91fc91c467ed806f21e117660368ffa8ae7085c22680570fd61fdc2ec85728e1b086442647078dc60962382c6f91ff5149613185248153004c24f80e5068218ac05484148def1bf43b246ef8c361dfc009849f01ca02a41a046df80ce3cd236ec06f22ad1b5601085d68c07180c38693628d930f0c8b046c5803a175a35ac06f22c11ac637c915e8d5f1abc8628649214d1abe323864521411aa636f87568aff1bfc86345679fa61be47e844779eca1be47b3420f87ce0cc422b801f0b0e083c3b082550e520bba22bc3310e7e0bc417a872f00020d640a7836d02960ef40b4861d25e615fc238425387fe0bc43c582f506220db4129814b0ace02b21ebc47707ad0a96152881906b20bc2006c457001902f605e87bc8bb7176c85a45b98e8a02e21efc8390e5d08c6198829105ea1cbc1b6874f010a052c11883bc83f7005c290928303f610fc1ef854b0b711a9637d8fd08d3f0c4c09246958a9e10fc33cc5190b6d076e38181da840b0814203841f010919962f986650df61a92332c0711fa91986199872e874b153c1d2465fa1c21bec86e44d9a18e1bec8614461a1a61bec8674401a16e1bec85943a587c610fc15784d9029a215c010847282eb154c0ba4133874a005c2909283087e183c2a2854d0b5606642e48413026611c21d2c3a50a424a0c0cc843f0a9216aa016c3e700590036006802110fe118415e84008cbb18a432c40f587da03d232cd0e70ca71bec87142e985d2018a314c6f90dfe43922ffd0bd0df242ea2edc6f92165049617b8734823f047c35781248bab176c424405d80ba1fea093c43f0bfe0f8a02ec1a100ba11ac1cc8126884f00542ea417587c610fc2138790801322ec00481748c03140c9b945b98b9216aa219c7110865031e0638b550b7113ee2a8802509f605c22ffc39b10cd17ce86486fb21951576154855c88d311a404545e78df6426a2e8d09d0df2426a2e5c37100f9132627c84c8892f0c6405541ab83560482216c66110710dae198864700460dac0284427857e219a1cac67b11990b2e35a82cb0d650e2e24b859d07e5030e1c580c2859718a41654033802e00cc29080bf0825064e317867b016a064c1ca86b0843b135428c851d07c6087443180bf0c3a10521e6c413079a10621cac39500850e9600b85210066104c2308017074a14842a485510826109c21686010116172407c41b58b4606d48fe86648b1f15e42c7452b8c0e182429545a98b2e0d7222ec67f0aae0d021d2c51908ba104420980010749162637c90148a0b18cc427426584ca0e4c0b841278b96049a280c5c50b9610f227ac3e3087e167c09344d58a32155a269c6450a021cb2261c2b5041112862b885e6852705a412c848507960a4a24dc5410be6155c1f94493817e1c3a22fc0130e291156008871482cb05941a6433f81160cfc24b4165a5ba0d9c1b6816502cd101604582bb070618ac2384383802614743ae42bb8a3a1f1a136c49b011506fe0fb867b037e12020fbc67b09421b2410e40478c9210fc02383e28373191c94a854f008e10fa0cac5a30435013e136804f09a6065494b8641037213540fb41b9832a013c269929703ee134c0ca92970c8217a421d8325034506560ca82bb01431bf43819188809f013c0ca84f309a6190433f8405087606e436e80a111221c7432f84c2809f0aec0ca84d30c8219fc42e84810b42166c027838284430884362438389e60fac38186270926454a110c65d0b12088489b43018e063f22115c4f30e061a520dcc4d30cfe06e4240804f809e12742ff40f981f208ac07942bb832a09c603786fd0e95076e37e90e4837b1bf481841b9832a13cc26986410cfe0e0c010885d090217142d484b308be1a7a0cac4d3032a21720cdc06d215906560ed84f507de134c320867f0902171413884d30cfe12042e281db09ea0fbc32083eb04da11540cd819509661b5433f86410cf21bbc26984810372141421d84050aee0aec22d83c707920dbc437419588aa19fc32083eb0329066e22a826d09a619fc24085c503b60fbc0fb819b037a12ca0fbc4d30cfe12042e281f709ea0fbc2d4833d06fe19620cdc19b0042076c27a845509a619fc240848703ee06e432085e90b4210ec36e8445064a0a5435480bb07ee20ac41991f724a20c0432988050ba11bc603690d0860341841808f028dab0c9431346a99fbe1a8e0369098837b18b40de445584da134c33f84810b8a13d43208455203601bc8b884d50d3a16a22ffc4d30c8219fc390445589ea066c01084550b033c9437d8f2288ab076c33f864109a613d40dc819b0902121c13685c507de11542ff882b23ee1b442c0881d00da428c35486d703ee16841bf81db09ea19fc26981b90336207424083ef0cb21a8a354c6f709660814351c06f225d16062dc87b30b011a7e30485e908e610ea136c4d30cfe12041f586790d3e) (ReplayFast.packedGroup 6 0x1e3432b4101831218ec02785a3036a09141f983e30a8215240df810107fd062631d854f252a10fc2cb84d310ae155a05cc06d0c510156023804f01720adc0c48683069a0ebc06581ab06da0e4c0368683075e437c86b82a9111216b43f7825f0fc61e540ee82c305ee0f6402a439380da429a0c4c047056e0e4c23985a3252a0622239c06f09d619142a78507252a053621f80210b2e134c0a6885708e513ae03690b487270adc023839309d6168c0da83e3252a15040fb91e3231614948f244eb80de0d4a1c9c0b906c301bc89942b78172011c15b81ab0dfe0d341b68683075e013c1b0806d20b90d8634183af06c21c64036831921b2194438482f704be0bc43ca833b07b20b0a1b0c06d21510ade037804701720adc37f906f09f606541a9c06d216d0ade037804f0dfe0ada16ac5a307890ade38c80fd008a45ec8c2913304321e9414f82f705e20bcc1d5833b25ba0d4c540871b14fd06ae0238683075e00940d587148173011c01386bd056e01b405c8658859f009c3248637063e0d340a580d2856f01b437f80b90df24392023c32508f60c94023880b0d2a01bc092c2d522dd041e8e580f98df6471a074c77f2101011e02383c3064a03a402384fb0c420c941e1880b075e20dc37f8828808f0c9402380eda2321bec88a4047864a11ec07c8679064a011c8e186450a9e4a5421f80ed10220e4a076c3250eb6011e07c80470cf20c94076908120be141c15480211e020adc03782f705a24192076c679008e03e40928325020e0b3c322854f252a10fc2cf839301da01bc16a43378df63c6a16ac6fb22d50b3e037916d268a0b441d787c106260bdc1b087351e39041e1928679008e03e408391430c8a153c28392950042167c78682d509ba0b3a16ac43f0a0616dc89e84eb2079049619291cb228a19142848507252a0aa40108f1f056e0bdc17882f307260c8c19b4107a32a44d428382a900423c5c03782b7229a0bdc16840f9808e0c9433c8589064a2094192877f064a03e431d86ff228a20ec8df40f9864a1bfc38c914505520c640f987f70e7620ec8df80f900de0b548b78f1f024a0b4207cc52f00ca3e8447380f91e3e041c822483b8f4a0bdc168883780de45ba023c325004e1af402380e98b12405a023c0470a92009c32486370f8a19e440780270d7a0c943248637063e03a4414c06f22d9209637f91c4901f0c943c1c6ff0df2472233cc3250c9f202c23dd0190df64052219d14d1e2210cc8b341ab89f6086c2ce80010aa206ac160c8510aad02e612281b50b46011c05c83f30a9211ec08082c08857066404540cb8c8a153c94a864f087e167445388570195092e215866e815f19e4057422790aa04f4125885a84171924013863704160ca4113418980de062221ec2f1101e0bca170c64505c20e94322854f09f64a5421f859f0a3210f233cc54f087e146c0ec8500815f0fa405740818f0602022edc63305f515e6428852c83d3079c44e81e888c301b42ed442988c219e2132c551004a10fc1bb857904ca10a240ec4270616212400a861d07b60bc41d5833b07a24b7498881e1103a005418583af1035208e1858849066f05541114031866e14242a7843f0062173240fc189231520761b981d303a1206e13d818290331be4294481380de43fa192c4750f960c94038854f087e19141d287c71025205e37d8fe4902b401437d9002864b1f2c94a854f064a205423a8465059e167c26e48158f960b8423a8645252a153c21f832507260f0c408843a864b1f2c0388475064a204e03b87bc8cf3153c32285b7087e19e41c948118b3e03b2192c54f07d24a6c34a82af06491a7e168869f26891f2e03887cb00e21f22406cfe50df63fa2273c3af0c4213ec3e184e6901701b433247a18f42449437d9128900b01bc8c34435a29e1bec8a944318312462437c918a83131bfc37d918681f315240078087086205dc0108435031203e2400c06b1e59140628084ac8ffb1bfc84747fb8dfe454a3efc6fb20ad07560ea844301091e5e1b8887d02d6110c3cb47d580d601c403b8f308fa701b43e647d18f1a1f3e84a86fb21211f363e487cba0661bec81747c98df21bfc818478d8df21bfc84945298dfe41520c3c31f06521f2c0c385288b6f10fc28d85b68d2b1a041d743a58d2a0e92273c37105a24d143c6878110da0ec43ff84e68f8f0b44018c14f00611e361b882d10f821e043ce83070f1a1c7a3e1c3710f861e0497887388f8721f43e0c371268a09743c043c18f1e0f02230c2e1066d0ffe15282e6866f153c3168427092a1d3401842658aa209920cec607033908c631e8230843b004c10e4193893a064a056c36701590c9e19383fe85b70f4c16d42b38c8e0cda0edc1db08c1052e159814a8c4700040cb422b8456188a07ac63901e913262e184c882eb055c0ba4395893a0e52205c06b081518d634183c4871f0e3c31a43a18b920e8219bc3c9066d1ef67fd838d8df63ffa1a1c311071a0d0a1d7d345075e0ec419e44e789f6139c3c040e987da0dc4168800502b20e3c07440ed86e20b449a280ed0f8a05623d9c7a900da1bfc7f347afa2021bfc87f443b80ea1992167c63b087e0f8c21d85790b3e0b3a3d4c06d1fd11e9e0388fe28f431bfc37c91268f2301c47ec45cf8c92011c2a485410cb61e4221ec08b0b3210f42e781028f23)) (q (ReplayFast.packedGroup 6 0x2d602883b90ee9020e1ca8083016900b6321802c89371bf48da44958dfa3ca2239c7032395103629c84ee87bf1bec29f43cd8dee0d2e28a91b085cf475c37f91d88497092c338429988a60d2a101c74d08ce0b9a0c0c18107e503ae012910d0df2442a040c239004a1ae4040826481a706ec013864901a61a0c3d6887701d60ab414c85a7267e08cc3b541bb86e21ec20dac01f0bad062626f86ec822f0fb42b28371268a0b443ec87390b3e045a04ac189010306ec23a843b064a08e40dd8081098211d40da8371075e4d140ce886d0cfa1e4404a8331065a01c4206847309c2001c04280c904ea12b404d4095847206d40dd8081064a080c9a283af0cfa1e441b8841b08ea136c26083cd0f861e041d8871f0ee602543d3848918621d9c5e143cd875e19f43c884c107da01c4206887308e502060dd8475036a08e419283c3087613041f683af268a19f4189832f04060204038840d036e11ca040cfd9220a0204874420380e23fa20ddc0ed064a106c0dd8101047218d43d086390716080c2ab83a58af61cb20ddc325037644647ee806d0dfe199488b8331268906ee11c83250c6a168c0dd82018c8e08c4198834707be1e1a0ddc7b30ba106d611c8325036a01c403a840d1f9616f43b68371268a0b4417d886d06860c441008668836b08e4192841b036a040430681bb1fba01b41a18664837708e420d826f079a06ea0dac239064a106c16583a508360c9416581b525590d0e1b882d110da0d0a1d2c2fb0c1a1db41368132859708c40dcc6bf074906d611c841b04de0b2c0da81b888e73f8c2398ef4890b152c250440d80e22002136c0170a4201242d4928307aa1674376826c85031a0c0d98281094a23e4371840c866b054494b873d09bd024606a863d0d060cd40b4809088e712242a344578efa4a5a22ac33d118e21da219c6390ce1077e0ef81cf09bd10a634183c707a60b0c24241b58dfe06d2170c3fb084a121c17043e98b460fcc1f185710abe17bc30943e5889a0f8c1f9852f0c010f7626f83448233168c1f6856502ee056c08c887487b7154c1f14239853a08e2058c6390cc2012c03e874f01610f362d183f307c6118c1a285ef09bd0e963238456873f005c24f83dc873b0e7437f8701223d0e76894870322390b2e0ca85a304de196c1f983e30f3a0674231836909da0d142f7810282e3224447c84a505020b2a080c17101da0a740804393873a0b2a0dac1b5213909b6453817f10a209b21a4c557056f146c1c54101856e0402192c0b3064a01bc7f4432581661bec0378fe4856f19fc16a823882e305c414ec6fd0e06449a0b8c0ed020205c414e82b70b4618d438842e1896a0d1215bc5a3078a18d417082b7101a0c9403790fa864b01bc7eb90ef0dce112c2ae42e18b460f8c1f98463068a17bc25042b79fc201bc87b429da2223f7c34e871c84df127c009821d079a160a132d10f0df6442a11cd11f0df6446a105c6830dde068a0dcc1b9213d06ee39083491eb106e60338f6e836b019c7b64189a2461bec89041018202179c036881682e343b437d90ea82bb004c2538688829b17bc26e41218fbe414a065d16b00d63e12063c6ff22dd024e03b8fa080ab004433a404780ee01cc2f9403184724972012c047006201541c98025031205340188055018e032c2b380470062013c04980c70d0618d40a6881d069a0e840ae818900aa032c09086ff0ca504860328f68818f06240a680c70ace031c0a6818902e201bc090417180de42da049c189029a00c40238027059e173c22a80930acd048637f90b4804b154401283db02e2048421f84270b2e15e20c4c7d3029b00c402a814c830f019c79f418580ce3d5a0aec27b0e0e12f207cc78920d9032e0188683008e168c0da8195048a05740dd84d10206174c259808b030a0e7a063c03110ea00c40da85a30a82152408185d30115024e032806f1eb900c6192847b008e00c43198019064a1734183820b101e0b8441484e7019500c602380930c5a0c9401880af815e1bfc07c40af8f06472a049c3250836203c04983e5015e061c32283a50f8e10fa057c80f08360c9404983e5015e061c32284fb20e241f4832829d0a0e10fc0108503018e3c020c3c093101e02bc0f58047064a420440e82648127203c19281870c82024c34a83a5020d024e0c3864101fa203c0578047064a06242a785090f2600c494a83a5087e024c4118503092a12c4189806f086506261928106830f203c02383250852041a057c047064a0fa440781890d7219040c391430a9e210c1d28501064a141c01092950b3e011c0378065225a1bac7ba80af04f61d4c1d083a8830f061c0c4c80f008e0c940c484292285062619281b9020d061e3208047064a009c31b8187019701b42f94047808e0154023832505c2203c0834055893609bc1f14047808e01540c480cb0f99062615b8055008e06242d181b507c64a542a085491ffa06a40348f3c8313011c02a82b708e60536322854f0a0e4a540c4814c88e73ff40398fd2856f1f2402ac04700aa11cc15b85a30c6a4a5440942b7808e015423984eb01960ada275c06f09a701b484b44738dfe011c02a84730b4618d4037910088e701541ffc06d213d0e4e08d92f1091a168c0b881ac856f01b484e41018f52427a02ac04700aa062408081dd817206fe03686588357) (q (ReplayFast.packedGroup 6 0x168c03686af218a0d1c19880a50e5d05ae01280230dfe41ea0a6c01f004a02f40a6918d234e0d1c148864706621cbc1ac83110a42183441c843e829b007c0a6806f004a05a68b186fb22bd053603686350b461a0c01290b9218a1f8418d40bd803e00943bb80bd00de041601286b0817b1a0c1d7806d004a15fa00fc105017a007c80790230dfe408419886ab1f9e4d1432a413180e217d2082c01f017a04c403891b9066201bc0829164826302f400f86ff00e246ea05ec131017a007c03b873306620bd403a859306e21992098c0bd003e1c0c80c40bd80e201bc00f80bd06621c0c8b78105a68a202a05ec701003e11ca028d1c70eaa4692013d07506d6469a00fc0510ec601bc00f8051004e02f42fc867f0c861eb415a81af06ea08bc12f80d3041208440b481c9046a1fac92880570ad23c82069c2b506ea1eb433f831f010a0f5c26a40bd809e455c08f806d2181009e05e8051004e4024098902106d6191c19884ab003e034c7fb83ef0d7a1afc178878b00023bec17b844d0b221cbc39b810506b2105c80d80c1203a05342018f34804f02f4028802702621af4810413180a202f42d840d381aa1d0205ec06f01a602f4028813106d6008c8ba4131a10a035483340d3817a1c6406985fb00471a0c34e802281a71c6411540bd80a202f403780d3026205ac06a85f882d71a748ba41318de203540cd40d380de034c38c82e701fa07fc41a87e30dfe45dc3d6868302d60cf443b85a1055a0dfc12f8233038a0732069c06d0bf902f602885f700de04c406991af22ae0cc405e40a586b20292069c0270d7a45d406986f0838b071404241318c92191c8d7408fa0b20dac85a405184e207e439980d50b25008e011832f069a0144047813106aa081a0fcc1f901aa02820fcc06d0bf61a0c1d782a2838b0c7c17b933e82d71a0c19e816b0b4e4a5a0dcc0731f85058e03690b082b701b482c414d8622116c0bb84b102b6166c29340a58f5a1a0c052413183760cbc01187ad011e05a410340919e0e0244793411f856a1a0419e401f803e14ca06ac3310c8e02f63d686830e5e0bc417a8359014b052c0b483bc80c3058c7d5402d8e06125200fc02d0ec600b400f806f0bf1007e016801f0836018405e80a50e8102f620d80a500e219aa052c3310372094c052408f865e008c0474061805a007c20d86830d3a02940308740814b214c0dc406188360184253408f82960d5c08f402d895e007c04780a5017a05341b5802d01aa07142c9807720263be48088fc704c61caa06ac3310c56214c19382b101aa000417882f506ca0ef43c391ef0262199c15e86d8838b01bc038868c829b007c04780a5017a0534150870103f1053604781c4817b19fc0a6836b0662214c15982f505e21e2c1af82f706e60834107822700d202f429a8300844f02ec1988587000200b412f826106f2127c1de86c7013502f617b81cd0fce201c1278295077a0d5418880d1073e13ac05e8ee4841f3bdc7fc8fc50a6a133a0e2c06f0d350296047801f038a02941068593041e214c3428047085e12a2107c33106d60c0429a91ef0e6e01dc0aed011058e3be2052c20d0b26029432680690e0601cc0ae8fd4814b191c052820f0e0640b2107c703204e3bfc14c902a841b01bc05041f980ee405a0e2c08f029b1c040a6870e832f01bc27b414d8dfa2012052c3e70c5e1da2047c01f08360b2c04787010a0e1c3a047c01f08361c0438184dd00ca40ca00fc01f011e4024381900c811f007c3aa87410eaa1cca00fc08f014a007c1a580030db904f62f681ac803f02940478539000613ec198801f0c56214c15880bb064e1e2c17a808506de202a06ac6430e7d007e001833101aa000400f82f500de01b403290ab1efe01c48aa867f093e0d040aa819681ab0cc4321820d0cda47ba052c08f004e02942dc8331098a04f436791ef026220c2052c08f014a14e41ef9177009e01dc8dd40a5838a023e0a680d5011e083c8d1807722ad023e0a680d509b607e431e820f2362468c25286ff235e0dac198907709564d1433280a50b1a023a107c0d5029a1c0c03891a881ab07e40a680d50dba05340fc820f01ab1a0c34e87e100da42e2048c32f01aa02420fcc227029a07e436e820f8e0601bc8b141f98c8e083c0fc4227829a0f320fcd1910e06463a0a6c0270d7a0b3c0fc814d09fa1c04038919483f31924277833104aa089c1c081f884ab0cc426280270b72192412a82ef0f4607e2277c4ef059e1c04283c70300e2472a06ac0d502960bd2167c06f0eaa0b3c2fd4501863e052a27dc06f229513de0328f8689db01b485944eb9e6e0e7c7de44e7848a1352270c0651f0113768d080611f750576813815d1e7d0d261a483c489ab0fac32192d886f3127c1bc809a89a3188437744938c3a0bea246c6df1f9d0f561f183c107e50d760ad848d020506262d1824510ea0d74249886282bb0e7c00985850c5613dc927815d26110186341849f0dda117c030834109aa0f52030c68307d6127c376806108be13441a086230bd605540c482b501dd134634183eb093e1bb4030845f068212b631185eb0ef112a603b86ba885f004c07d84a90eca119c21781770ff10536013814c844f009c3248227098905363fa814d10050206040903a894f01942d944a58b8240221dcc08122110e568b384cf1e21) (ReplayFast.packedGroup 6 0x8f2087c61f03f903ce2df840b0be5023e024837280a700541e983d1061e0a142b7404986160bc417983ab0c3e00540bb879f03a60ce498886a70445010637a8222806701a479d4017802e01bc0dc401782b63f12007c0691f3d003600685db0066003417d862b0a4210fc1f98025011e003c2c78471001a14841f9843f0066023c020800f8bd2148400b8413070615dc00785aa8083023c013800d05f618bc02080330a4210fc297862b0c360fcc2f48493004a005c22283a302fa11a42cc85c906fa03cc17b830900a6027412f828b0b160f2c16b83730dae0bd41898049020f01bc03b847a8093049402482190272043c3f283910bb903963e580ae811f00cc020804f817a047a024c0711ff100ce006852107e6005c2d4861700660b040bf40338b52124c24f803301c90106006852107e610fc2f482fb0eda18ac0128017011e04cc2d581fb0b92171407984130082012200fd1bd0df646fa006c5d5029a0554341840d10a6092411c83e7009e13440ce800d003e066a027c40d069a02b434187bb02d6053c3b1816d04321f9490691f70da207bc0f88903052a0c4c27881ed0f2a0a4c02780bb0c7e0b8c45784b509d2053c2068421020e11142c0836300c506ae253848c833b1a0c24f86ed0682117c1cf84ac83371a0c24f875f0dd90656341845482ab05540b8c1850be905560b886fd0e0605520c2c7030f6d029638180a482e301c43b1416f80ea076a0b6c16d029e1bec10c91d1109a3e9a0b6d1cf23a61c347d540838106120c1e9829682d71c0c37e8fb900ca40c20b1c7030935057603a91c8826304c43b1415580e240c20a7d1cd0df6473a0a6c14b014317e4050814b84e204860378762823f1f542708ff4820f18fc10f84530ac21f72082c6390405040e0128404816b02d417840fd9032048207cc02504dd03ae01285e081d3148c0ea40d5893e087205ec06f095102e633d8170801f003c22d40a58dfa4782013c0271019007e00f929a804f009c11c40a387da19fc31f862707161464204845c811f185c1364027804a009c132405186f6040a013c7a1012a009c23a80250006040432683ed0c7e19fc313824500a21bec1ff405180da16d2013c07101d9007e3dd82048007007c001871300a2000c013405180a2000c00f80ea80a3007c04a8003011e01bc0518071014a014426940a5817243ca051c095023e1eba047c01f012a023c03790f5023e1a8a001c08f003e028c7ef80251fb6025400180a51fae01dc7ee40a38146023c00f80bd01aa00941dc40d58eaa441a05ec0a3011e007c001806f21ea009487840a3803e0254001808f00de43d405280a2811f007c14e4027803e0e72011d00d0df6402a00fc01f017a0cc417a86bd00020d1c35f864705220f0c3c38023004e1cba011c023011e034e06380730d49023e05e86470662007c17a872f068e1e1c1488359011e0ef421682110d7e008c07e87370a5e0bdc01281cb0fca4834069866500ea1afc0128ff5200e08c40ae40d383463fcc77b87bf1fe1031e0398fd4817b008c3e64091866e3c7a011c06f003e02440118003014a01c409240b5887e053c398409180e2008c048811f003e139c05a40b98c86196c01282b50d0202e430782af02d902e601283e30db61782048c80b00460144230402380de008a013c3cf06b203f40d784f902aa0532011c01f004602e4013809107860cc49a2807120c9024600f80230172009c04881bb00e202d6063916c812302e400f8023004e01c4074402785aa0654341865b017a03e2011c06f004602e4013880a811f0eb40a58372804f1c6406a806d011d008e037880b003e046c05c80b50a5e05bc013802320d1009e05c8027003e046c05a852f02de10fc28184cd020a10dc225844d01f20d3404886ff2112034c7824091a116034c04841058172007c08d80b50a5e05bc07c81070dfe0412083c02520ba41cc1378184816b009c05c80b50046460c37f91848047008c3fe908c816b11e441a87e3020e03e419780b505ea1e2c9504107804606aa082c0230f9d02e603780b881fb0d64188860d107102e607e801f01720d1c14886bd0c8e0cc435f800105ea04143c383cf020e0fbc0368665035e1cbc0aa84f906b205360798310820f02e43c3852f020a041c00f83470c8e0cc43978359268a1afc148802700e20bdc8a683950c1a0c42083c80b020b007c05c833105ea0d1c17b829101fa009c06a80bd06e61e1c1d6852f077a08440e587e5241a11e40b140bd868e00942d1819d06f606bc081928304de1f5a05cc0b9017a01c408340bd817203f4013801f004a02f416a85a30d060f8c1f98883230614bc2818345099a121c23182fd22a102f60df80b980e202f43c18027003e0fbc29e80fd004a02e416a85a307d21a0c44181b5068a121c22885ae81a70b7c2808236817b1e0c07e801f0172009416a85a30d060fcc441834508c61fea052c33105ea0a441a384e709aa0dcc15c878723de10b41de40518c86059406984c2804f01c400f802500a202943bb8026814b029405e806f004a1b2483140bd804a008c1009078814b01bc0b5810480a3007c01280bd014a46a437d8050814b02f407e814d07de007c01280a50336168c35a81af87c60fcc2b8819d068e0dec081852d02ee0e3a0cdc0a500de009403690aa814b00940f58635069a)))) (q (q (ReplayFast.packedGroup 6 0xe400c80be807301540078533015a003c09d8039015a04fc00781eb011e0f2439181e9023e04da047c0ad028a09cc09f8443001e143c042813903cd00e6056814504e604fc221800f01de0db4042830303ce12fc1ad81368023004413d8443007218743b6841f04b204d416d808e8073110c13d80110bca213c01c849905ca02141b692fb0ffd015602a80be80bb0dc49a2886d07650156056801503d618cc00c805d04f6141402a8443024e00e411d80cd0931017600a800f0c66006404981430fb602b404f830700ba04bc0964143815a09e4007863300320054049809f00ba04bc007812c82771b34206413986b60d3c09bc731081904ce456840c825f0dc40af412d82de05c2093c307003218cc427827b10420b9401c8498815b003c05082710159048603786c0823f04b445040e58b8a12ca06ac3030c15032e42c840c817f003c29940bd8d1a4592056c00f024102ae37e8746813f13942d240938a560e6420c405d8c2a186420c4017802e411c3819054802f1bf42b6400f802e017400783af0f2e1a0c97882bf035a055c072400f80ba003c31980190536147404985a308c60f8c20a80bf0689024e06a80170179003e02e8017002a003c30885a305aa19fc012809f0159003e00b800f0126032a007c093002e003a049c05d002e009400a809305aa168c33f80aa81ab005c08f4093802e024c08f40b580d60492049c0170df601a404940ab815a184404fc19907b9027615287f110bd025e0b6843080bb017400b801d803a3f440328f64803b007437d80651fa9023e1818084810f0b741b2405d80ba019c00b87b480bb005c033806d00a71bec79f404f8df63d2a023c6fb216d01060338f3a80633e2437d8f84803b1bec7b4401783d6004400b8039003a18cc14d82bb0b9a14641838303008200c4978836f028e0582020c0110c660a6c28c82bb011d00e6008876d06e2110c2f293450ffe04e41d88084803b005400b801d007201042184039803a005c05a81570861005e0088015002e18cc2e6830702f600e413d85050b7a12f401d82e507f900e600880170c6617341818307053600e4018811b008e0cac0d2854d0941011e00b80390c6600442e68307060600c414d801d08d6013c2184039802e014c0974017802200540f58039002e04d41a6827b0f2a06c4181836d05120b6c16140178072009400e8015008e1b1404b8169003a005c40f83190a7a02ac3824047803a00e400a81eb008e11843e6403980220fb400a803900ba04d40db827b060e05ec0938133013e150c2a5842a807303540088015024e04cc2a68545007204bc09a827b060e021c0bd83f5075100e601c8149050e076496e8307027605ec1d4809d0a2e1b2a097c0d508ca02ba06ac175016b009400881eb0169017600e805c816b00a4043405d824a01d4200401d8022005400e871500a601742d18245015a1734251817906060ea438f818e80bb007402e8015049a025c0ee87cc812f00443c9809705ea0bcc1968307031e060a04bc793012e014c00880d5016a063c27f8372816b02d41c540d58f26025c02980110e2a00ec1c580b5031e0dcc18381e0816b0cb405a85130992086a04bc6c507da014c012862d0de609040a18303050604dc06a812f0b3a03c42c78063011a025c313828f0901025e310809681ab1bcc183817d02f6050c14182410c5a0fb402980110e2a18e4089832d0e5e1d341bb854b0352026401e80978da619c2029c0110c66014a02ec1eb002a093400e804700e61972029c0d50535011e0088715004a1e4c029804700ba01f4014405d86e60c1c0b54047878e0cb402e817b016a150c023405380221c5431686390b9a0c1c0bd817d065a1cbc3a686ad0a96011e0d48622803b014c0238015003a05b4020c01107da06dc3c780ad004a1e4c09b8041031e050c04b82f3060e00c404281d7019205fc031409786d20e8404280c9012d0106196804083071d1404241819f821bec7df417f8b1e11b20bec0110c5a1734181855882f723140c04133825e00943078126825f0fcc1cd80ea820713241d2852c81e3009443240ad8f560f8a029c011004a07ac043802902ea014a00ec3ed015a007431980110b9a0c1c18180ad00620a6c027816c815b0044319829b0a320aec0f58047011f009404380290206153427a405d865a152c05a405380ee02ba027c32d090a02d2018c085031e00c200ec1430342017400e8562809346a437d91a480830dbc17a403f803a1c5200ac84906160bc41d58041002a21f41c28133025d005602080ad10920c2c17883ab084e0054027804906e605ec142803e809f0104056884906160bc41d58015009e0dcc1c4838701e200fe0f0803f010d013e056804f084d0106056884906160bc41f6801500a621f409a836703060d4419c804080a7212418582f10756109c31681eb02fa014c047417d815a109c424830b05e20eac0f580150c5a07440b58373009f0914027416d80de1f320b5c3d3070e15ba0adc3ed2531003e03b800e82ab19ec16a410f8df645ba056c14d03d621f41858155070a04cc21382f305e20db4056810f0675055600a814d061604d443e82f305e20d9c0c1835100820ccc206413984e6079416c8256826b015413d84070c3a18b40f0819f04b20bc41a786a703e901060208182826700541e881351036) (q (ReplayFast.packedGroup 6 0x15416886fb1fa90326062860d0c560d0c3668664811300f43e680890c56032436686fb00ea4062064c033071902263e68089018b04dc001408982721bec00580270f9a0094019803d201a3ffc8028075003a406434185731dfe0374044409f8cf6016a044c4f3030e042a01ec7cd018a04e40058027007a08640649026807b027c18980c50272002c013808907de07c43f787e3002221e437d803c813f022406b9345013e004437d8057026601d407c901881af00cc3de40c98df6004204fc0bf013e0072062c003026e1f32044c0c50272032404482f08193031409c83310f99031640a80110016009c01286fb00461dec8134011808200440358f3a8023010406280c90baa004403b8ffa8193010406280031fda00340198ffb00ea0d0c7e84041818a40543a5901f0f9a00cc7fd869d003a3f4407c8040818b0314043900a818b006480180c50f9a000c7f6802700663fec3bd80c9204a3bf406b9015003a1a747e8804101bb18d42ce85970d0603d41f680dd0076046419f40d7800601ac03a8f3b028a3f42062d0310dfe40bc0058fed018a0d1a064c00b0072009a062c8cf0006148c175800901131ca43e6405585ee009409c80330016009c37d900d200a35947ff8d690ef6015441a883d0fc6488435b92630df207340e5850b0f9a097c135826904ce08541e18f3f1f92042404488990e92051c28185111f82045c7ea80750716406202ac1390016009c012900d0ef600cc7ff82f7018a14bc1f1843f0a061f341e18fc901ce14c429d813b0842111422380550192084c13386a106261ab202acfc905ee1be46b48d65004a40341348771039a4d8c26587eb0fce1fa4247813f20321b9437488610bd60d340b280550d261c5c44b81a705d60bfc07f40c98016009c17b802507863f2408686f9201a0b1477f8d6900663ffc6b2814301ae21841cb8317112e113c3a4821100c605249b18489092204fc80c8f3f08fa17ac0d880c9023e02120a4c25f02121fdc3f787ed0d6e051e1fd868f0e2d050e00580271ad235943b7848f076e0fec491825f105620b441791f70dca1ba408486910e2e022444c82fe82770094806800b004e1f341e18fc90a7614c408686f91ad200cc7ff8d65096a107409d831d105620bc12f826904ce47dc3748109011222640a1874901ae1dbc38b41438f9a00940198fff201a12dc25d801d2059042618b81f3052a0a9c331902c818b04e40058027004a40343bd902700663ffc17b83ed0f7e108c2128eff09c6112425a813f018a1dbc3b8814304be09ac34582671e7e06dc7e4810d0e1604ec3e6882b10e204247ea8145822e0d0a084cd6900663ffc6b280750212007480c902d0f2a0a5436141438e164d8a062c0331ffe12d409f84451dfe002c01382f707da10e479f81b71f920434062813b124620b441782110dca1ba434886a90e2d04fe2438489114e406209dd21107f6177c80c40c5804a00cc7ff8eff07da0bdc005802708723cfc0db8fc9201a11242718d691aca1a1c281850d0a220fc41f9843f1f820edc0e385e9022e0c14184826904ce069c7ea8109018a18140c68a74818b070c04480c5072e062c04280c91201042608485e2821b085418a844e821302240868317074e042209ccfef0df63fb209bc52306620d1c17a80090e5104d601c87b88107119c041405f81de017c26b413380da061a093c1971ff904861b3880880b70f1402d81190aad047e1e28557007e1d441918730823305942c7885100c5044e24e85190ead042e81182d51fa9041e29e849681e70b5403690c681ab0fb408540d380ca006201ecfc1001a401201dc0c9007a00ec045847f0591031e1c582b70a3e031c04540cf8682122c24040c78aae0dea04dc28d013502e605c81b30b8e0a0205dc06703b5007606380bb0c7e0074102832305e20d64397403f8a860cfa00ec695003a019c036803e819b1a041a440cb83b601b400c40c78d2a193a05fc09f0066049405087990802176437d806d1ffd02de0198124813f027c23a8695087502b68bf86fb22f9027e01980710f79024e8bd86fb22f1023e0058026810f009400c407d82c613a2029c1770232168c1ae40518b460fcc1ed83c107c500ce08380330296014c03e81770232168c028816c806700cc083805302960fbc03780730f9a0f0c02b85a307a901f603780d280af1a947ea40558fda49b42d183e307e614bc28182e080a701bc034803e809f1bec821403f80a63cea01cc217089a1a641fc8503087e14bc05b87bf062620d42ad82f0805b00b42c040338072041c0378033003300643818762806700cc01f80f9024100fe33f82d5018d00ce37d803f01f200ca01fc67f05aa089201cc06f102900660de9022802b013c7a4400f8b4600fc1ea400b815a002c13e867d0c6200e43ca83e1088600540f1800f02cd00563188303010e0b4a007c23f019d002e00580ad002a00443b6800f03b601f40d5400b815a006406a85f1001602b40078054803302b401c868307d600540088019001e103409983af022602ec0ed805700fb019c05540578b0213c4274814f00ae087c033886b0ce63e9201cc015015a0044007840d01e60dc43cb82d1268a01f43e286070bda1f5c0974019801e00e400c800f015a03542f8800b00ab1734183808506da032a00cc00f003200e631985328033) (ReplayFast.packedGroup 6 0x47c1024001802e00340638000802f003434183af03ba00f2009c0e9001607ac012805b00350036074800b01da03a40058013001a00a2009c013003a1bec048801700823e82009c01d01d2004c37d801f026a465a00fc01d01d21bec05781752106004c10b80230e4e1c940069045077e0be409580350972007c22780db01b2111431583130a0601ec20886ad07e609447d0401d81d2004c00e91bd0ef6464c074800d001600a608a80e70cc90076074800b003a0b449a282f706261cd478d80e7075e19f48e082d105ee4d141b8876d01d2002c0f583ed001a048402981fd23263e7c12e87c3017a100c12180df088a038a011c7eb0fee1a5a009c013004a0122009c03d0d060ebc0128012802f005c01480231f8100a6029801d822a199200bc0e90016009c2798017003a4012011c01d00e2411200ec0e90016009c279801700e2465a00bc0d10052005c01191bb0daa1b148d89087020e00cc8ef801d22ed008e00b8029004a00ac8d480230d0603ca015c02b005200dc02a9082806f00a436280d1006641bc00e87d08057005c01481c1006600ac8b781eb00da035c332402b802e00a401981070056462c34183af00da439a015c03307de034400e806d00a242da00ec01d000100a60388016804700cc8b14017807a408a000c0e90016009c07481eb000202e400b809f004600040ef868301d201f4206853301820c34052401781d2000401181df03d602e400580170037006c0148714802f00ac07481eb0852005c01180370016013c025840c806f03a40f580010172002c0b2863501060f0c0d1801b0c961c542ab858f0a8a10fc2ba857b064219dc123805e805703a4011801703d610a400080b90d0e002c317803700361c54014802b0786019c01f82f10aea0bdc297854503ee229c07a84b504be07343f2920d084a136201fc0e90c6a010c38a841f0c5e0fac189840f06420ce408e805f010a091c1bb829505ae1acc0f984870fee1fb41fb85fe805703a40f5800101721a1c069803680470094065801781d207ac214800101721a0c43b8371067a09dc3a187608003005c00080250d060ebc0ed4017800201b4043400180021a0c1d78023002701b426c40018d3a106c015806301d207ac2148013002e103431a834d02360db401f80570aae21442a2812300b20c84000808504ea126202bc063007e18d42ce80e903d610a434183eb005203c406785630b1e03fc02b83d9087900fe31a859d0d8a046407840138056005c06586350b3a165c1a6836701d20db4009800b012a106c34181eb007a018c01f838b023e0cfc06786ad0212040c2bd80850232121c189863904ea1e5414a81f30fee1fbc3f687e307ee088443c806d2175018e34180e903d61c1c046875f114d015e34183eb01d2002c0f5831106aa0f641ab80ff00c600a42b1404b8c12012c19980b10aaa2284398404f89be115a015c0170836037200bc41b002e013c015805703360454030402b8eda082c0154057809e005c341805700ca214c054847680af03a400580950432076c02b865f01f203dc3708f6280cb3d8407c90cc809f01e401580bb0083019401e402b8d0603a40058195078e0f440154017802e106c0cd80aa802f1a0c38186fd00ce0ebc87240158c720c8c1554013802e004c00a80772085004e00a8529002a010431a85970026414c31c80c880830054020904a802b004c02086fb01fa413431c8077208a1a0c1e285970191004e08980fd0026010400a868310a6041200ac015009e1bec0359044809f01ac8214013808204140c080e90082020402a8153002601c4027408181d2002c2de802503d600a405880fc8027004c012904d208240d4315819102a604a415d808b20ae15f44054041802e03a400580810432043422782f705a2010481c811580da00f2020c6fb206e01d40368040821b0434089d0510df6413a086c01701d2002c040893102160aa401e410b843249a44444105a09a1bec82540e9820a01cc074832906da0bd2084c85106ed0416001807281130224316822d0c7a209c12540898c5a209c044405b8d06016a07fc2cd04b103d60a888a70d0609641c9825a81cb1bec072407380e60392044c2290c7a0222072c0e502710296052814e81df18ac08240e780060d0a072c0f506c201b434e90a881c70ba421940dd866a122c07288a681af014c1a140c982060e2a05bc00b001a0c42044c56b0cdd0176019915480a7022402e8117016e014c02ec177029a0dc4097805d0e7217b443b80ef04ea09fc1bf83b505da0212044c077006611d4050805d82ee0dc409787390bda16942e185c501c60454184827500b901de038803c80e71bec007c089226201cc044913100ee035c89c90a5019203748a380250b4644ec1f28f0f000e014c00740d7811244c403b808901ae039a064c08901fe44c203bc077019103fe0348f78811302240648071027103d603880c88113039c34182d501124292073d14701bb1c0c8a440d7a26201a47bc818900e64292041c5a9039e064c04580830225015602a81b68193451437d9140800b001c02a8004817b057c09e815880ab01541f583ed02590226036813880ab00cc31283af00aa01c41f685931fed01561f683eb017900f60088033071a00f43e6805501ea1bec815405580660e34044803d0f9a031409c800b0192))) (q (ReplayFast.packedGroup 5 0x3a43ae80712396172c841400f8e061bf40ae400d800200b2004c0070012002e34183af0002032a004c001001203a40b880750d3e1992004c08f01d1001e00080a0800701f4000c00d0006000405f4003801e000c17a82f1001201cc0198001086200cc003802b002e002c001878b05e2003c0008015016e0c448a980351f12014c1a9803c800f005c019800b00061e2c178800f003a000437d917d001a005405b8311229e00d47c2805309da00f2001c007006600040018031002e007400080350159001e0198013004d000e0198013000210d400b8023012a007c01c8017004600a400f800d065a000c1918025001e18e400e8013000200cc189803d0b76001c2eb801b0552029c2668b710a5e111421f83e30e5a165c3a68011007606a404d80e1013100a6000803300ee0492013c0010869004e00e80230002000c007862b05f6004c006832301aa03bc34285a9011600962ce879a80270f1c1e4832b065a004a011c00b003f000c039401182221d341bb4003818a0c7c001800f003a00940a0822d013a02240b9802f002100260018303001100462c7846e801f00cc007801d004a00041c8915b22ba456401e8011008a458c895804d00161bfc013888900fe042c8b087f3098e0bdc29b805d05e61b0c1c584410eb2030c5ac40118002009400780c50f09003e01b8001001e0c940058022801f007c00780c50051003e01f800f04320074000918122fa1b8407b8010807f000401f80e50df600047ff829f0056133403f403780de00f201ac069006e00d42d18001016900d601a80670002011a01bc03500ce000402383f300d600dc01a84910a0600040878245084e009c1358602807f1bec8c24037806a1be403c8001006e0f6c09340378922140c1fd883324a200d41f7839b01d6031437d8001226640fc0058595004d00d6248806700f20fbc00e800100d200dc28183fb10564834859803500d645ac1f1852f084a12d41a28199096500d60008034806f01a403383f3000242cc01ac5a300d645aa015c01d000245fa00ec033003a008e0008431018a01ca00ec023003a005c0058001086202cc3bd84350c5e0eec04180b48047007400580170002008c21a877b0165008e0158001006210c400e8017001618bc07d83bb088a0c9410c802324da1084260801a80570004018801d0c9a002c0f58017004a0404092877b08b210d2014c0010861007e0008092803b007c00080770039007e000803d00da01c4857815522cd007609280c10861006e8c286fb2301005e0128001006605a2009c3110879003604b8001807a01c40068683002e0f142ce8001019a028c0ad83c30026) (q (ReplayFast.packedGroup 1 0xc000818500d6008400280aa8003000c0088001004200140358060801f002c0074011800205c2007c001026200043818701001e19949a283130032) (ReplayFast.packedGroup 0 0x33000e0024005800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40531 : (runProg 6 (evenMask 217) (s40531,get4 s40531 0) p40531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h71 h73 h89 h104 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40531 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R Z7130 u71 71),(R u65 Z19 65)⟩,⟨Z979,Z5217,Z979,Z979⟩,⟨Z1751,Z5764,Z1751,Z1751⟩,⟨(R u48 Z2466 48),Z6368,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z263,Z3830,Z7375,Z263⟩,⟨Z1131,(R Z5339 u127 127),Z1131,Z1131⟩,⟨(R Z1920 u69 69),(R Z5856 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2720 113),(R Z6590 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4782,(R Z7511 u125 125),Z519⟩,⟨Z1333,(R Z5480 u127 127),Z1333,Z1333⟩,⟨(R (R Z2135 u73 73) u121 121),Z6048,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6771,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z720,(R Z5028 u127 127),(R Z7682 u122 122),Z720⟩,⟨(R u32 Z1534 32),(R Z5649 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6206,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u125 125),Z6974,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R Z7156 u71 71),(R u65 Z118 65)⟩,⟨Z1005,Z5242,Z1005,Z1005⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5785 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z299,Z3874,Z7414,Z299⟩,⟨Z1163,Z5375,Z1163,Z1163⟩,⟨Z1958,Z5874,Z1958,Z1958⟩,⟨Z2773,Z6632,Z2773,Z2773⟩⟩,⟨⟨(R Z560 u73 73),Z4846,(R Z7561 u122 122),(R Z560 u73 73)⟩,⟨(R u89 Z1389 89),Z5526,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2171,Z6094,Z2171,Z2171⟩,⟨Z3006,Z6863,Z3006,Z3006⟩⟩,⟨⟨Z748,Z5066,(R Z7768 u125 125),Z748⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z6244,Z2336,Z2336⟩,⟨Z3328,(R Z7015 u125 125),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z176,Z3654,(R Z7264 u125 125),Z176⟩,⟨Z1031,(R Z5267 u127 127),Z1031,Z1031⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6456,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z372,Z4572,Z7454,Z372⟩,⟨(R Z1198 u71 71),Z5399,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z1989,Z5974,Z1989,Z1989⟩,⟨Z2807,Z6668,Z2807,Z2807⟩⟩,⟨⟨Z621,(R Z4882 u127 127),(R Z7609 u122 122),Z621⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R Z6130 u71 71),Z2217,Z2217⟩,⟨Z3067,Z6904,Z3067,Z3067⟩⟩,⟨⟨Z883,(R Z5137 u127 127),(R Z7809 u122 122),Z883⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6294,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3420,(R (R Z7052 u71 71) u125 125),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z192,Z3762,Z7325,Z192⟩,⟨Z1101,Z5299,Z1101,Z1101⟩,⟨Z1848,Z5833,Z1848,Z1848⟩,⟨Z2669,Z6544,Z2669,Z2669⟩⟩,⟨⟨Z498,Z4751,(R Z7485 u125 125),Z498⟩,⟨(R u96 Z1241 96),Z5427,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z6016,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2841,(R (R Z6708 u122 122) u125 125),Z2841,Z2841⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4933,Z7658,(R (R Z670 u69 69) u73 73)⟩,⟨Z1486,(R Z5597 u127 127),Z1486,Z1486⟩,⟨(R u48 Z2243 48),(R Z6162 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3112 57),Z6940,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z930 u81 81),Z5178,(R (R Z7841 u122 122) u125 125),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),(R Z5742 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z6330,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,(R Z7089 u71 71),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3528,(R Z7138 u71 71),(R u65 Z63 65)⟩,⟨(R Z984 u81 81),Z5224,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6378,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z287,Z3847,Z7386,Z287⟩,⟨Z1142,Z5359,Z1142,Z1142⟩,⟨Z1930,(R Z5861 u127 127),Z1930,Z1930⟩,⟨Z2748,(R Z6600 u125 125),Z2748,Z2748⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4802,Z7535,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1339 89),Z5485,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2146,Z6056,Z2146,Z2146⟩,⟨(R u57 Z2950 57),Z6796,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z735,Z5042,(R (R Z7686 u122 122) u125 125),Z735⟩,⟨(R u96 Z1548 96),Z5659,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,Z6214,Z2307,Z2307⟩,⟨Z3234,(R Z6981 u125 125),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3632,(R (R Z7164 u71 71) u122 122),(R Z139 u71 71)⟩,⟨Z1017,Z5253,Z1017,Z1017⟩,⟨Z1797,Z5791,Z1797,Z1797⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z310,Z3878,(R Z7422 u125 125),Z310⟩,⟨Z1167,Z5379,Z1167,Z1167⟩,⟨Z1969,Z5930,Z1969,Z1969⟩,⟨Z2779,(R Z6644 u122 122),Z2779,Z2779⟩⟩,⟨⟨Z565,Z4862,(R Z7566 u125 125),Z565⟩,⟨(R u89 Z1397 89),Z5537,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2184,(R Z6102 u71 71),Z2184,Z2184⟩,⟨Z3035,(R (R Z6882 u122 122) u125 125),Z3035,Z3035⟩⟩,⟨⟨Z773,Z5071,(R Z7775 u125 125),Z773⟩,⟨(R u32 Z1582 32),(R Z5697 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u125 125),Z6262,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z7020,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z180,Z3672,(R Z7277 u125 125),Z180⟩,⟨Z1040,Z5277,Z1040,Z1040⟩,⟨Z1820,(R Z5816 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6466,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z391,Z4676,(R Z7465 u122 122),Z391⟩,⟨(R u32 Z1209 32),Z5408,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1994,Z5984,Z1994,Z1994⟩,⟨Z2817,(R Z6678 u122 122),Z2817,Z2817⟩⟩,⟨⟨(R u5 Z632 5),(R Z4900 u127 127),(R (R Z7631 u122 122) u125 125),(R u5 Z632 5)⟩,⟨(R u32 Z1431 32),(R Z5571 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6138 u71 71),Z2226,Z2226⟩,⟨Z3077,(R Z6914 u122 122),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5144,(R (R Z7816 u122 122) u125 125),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),(R Z5724 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6302,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3432,(R (R Z7067 u71 71) u125 125),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3794,Z7339,(R u5 (R u1 Z200 1) 5)⟩,⟨Z1113,Z5304,Z1113,Z1113⟩,⟨Z1859,(R Z5837 u127 127),Z1859,Z1859⟩,⟨Z2673,(R Z6558 u122 122),Z2673,Z2673⟩⟩,⟨⟨Z502,Z4761,Z7491,Z502⟩,⟨(R u96 Z1247 96),Z5455,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6024,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,Z6718,Z2865,Z2865⟩⟩,⟨⟨Z678,Z4946,Z7663,Z678⟩,⟨(R u89 Z1498 89),Z5611,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2255 48),(R (R Z6167 u71 71) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,(R Z6945 u125 125),Z3121,Z3121⟩⟩,⟨⟨(R Z934 u81 81),Z5185,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5746 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6338 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,(R (R Z7094 u71 71) u125 125),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3566,(R Z7146 u71 71),(R u65 Z67 65)⟩,⟨Z989,Z5230,Z989,Z989⟩,⟨Z1759,Z5774,Z1759,Z1759⟩,⟨(R u112 Z2479 112),(R Z6390 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z291,Z3860,(R Z7395 u122 122),Z291⟩,⟨Z1146,Z5365,Z1146,Z1146⟩,⟨Z1943,(R Z5865 u127 127),Z1943,Z1943⟩,⟨(R (R Z2755 u50 50) u53 53),Z6612,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z546,Z4823,Z7539,Z546⟩,⟨(R Z1359 u122 122),Z5503,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨Z2959,Z6821,Z2959,Z2959⟩⟩,⟨⟨Z739,(R Z5055 u127 127),(R Z7740 u125 125),Z739⟩,⟨(R u96 Z1558 96),(R Z5671 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6224 u122 122),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6999,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3639,(R (R (R Z7171 u71 71) u122 122) u125 125),Z160⟩,⟨Z1022,Z5258,Z1022,Z1022⟩,⟨Z1801,(R Z5795 u127 127),Z1801,Z1801⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3883,Z7430,Z320⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R Z1974 u104 104),(R Z5943 u122 122),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,(R Z6652 u125 125),Z2783,Z2783⟩⟩,⟨⟨Z591,(R Z4867 u127 127),(R Z7575 u122 122),Z591⟩,⟨(R u89 Z1401 89),Z5545,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2198,(R Z6110 u71 71),Z2198,Z2198⟩,⟨(R (R Z3048 u121 121) u127 127),(R Z6889 u71 71),(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5086,(R Z7781 u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5702,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6274,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7029,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3710,(R Z7289 u125 125),Z184⟩,⟨Z1070,Z5286,Z1070,Z1070⟩,⟨Z1827,Z5825,Z1827,Z1827⟩,⟨Z2646,Z6480,Z2646,Z2646⟩⟩,⟨⟨Z459,(R Z4728 u127 127),Z7472,Z459⟩,⟨(R u32 Z1218 32),Z5412,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6000,Z2014,Z2014⟩,⟨Z2832,(R Z6688 u125 125),Z2832,Z2832⟩⟩,⟨⟨Z647,Z4905,Z7650,Z647⟩,⟨(R u96 Z1445 96),(R Z5576 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z6146 u71 71),Z2230,Z2230⟩,⟨Z3088,Z6925,Z3088,Z3088⟩⟩,⟨⟨Z921,Z5152,(R Z7824 u122 122),Z921⟩,⟨(R u96 Z1648 96),Z5729,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6314,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,(R (R Z7079 u71 71) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3820,Z7354,(R u5 (R u1 Z207 1) 5)⟩,⟨Z1121,(R Z5309 u127 127),Z1121,Z1121⟩,⟨(R Z1869 u104 104),(R Z5846 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2677,(R Z6568 u125 125),Z2677,Z2677⟩⟩,⟨⟨(R Z506 u73 73),Z4771,Z7503,(R Z506 u73 73)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5462,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),(R Z6032 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u104 104),Z6726,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z694,Z4992,Z7667,Z694⟩,⟨(R u89 Z1509 89),(R Z5631 u127 127),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2269 112),Z6174,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3176,Z6961,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5192 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨(R u112 Z2434 112),(R Z6346 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,(R Z7108 u71 71),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7151 u71 71) u125 125),(R u65 Z71 65)⟩,⟨Z993,(R Z5234 u127 127),Z993,Z993⟩,⟨Z1763,(R Z5778 u127 127),Z1763,Z1763⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z6400 u125 125),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3864,Z7404,(R Z295 u69 69)⟩,⟨Z1155,Z5371,Z1155,Z1155⟩,⟨Z1950,Z5869,Z1950,Z1950⟩,⟨Z2764,(R Z6620 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z556,Z4836,(R Z7545 u125 125),Z556⟩,⟨Z1380,(R Z5508 u127 127),Z1380,Z1380⟩,⟨Z2164,Z6084,Z2164,Z2164⟩,⟨Z2999,Z6842,Z2999,Z2999⟩⟩,⟨⟨Z743,Z5062,(R Z7751 u122 122),Z743⟩,⟨(R u32 Z1573 32),Z5683,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R Z6232 u125 125),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7006 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z172,Z3645,(R Z7201 u125 125),Z172⟩,⟨Z1027,Z5263,Z1027,Z1027⟩,⟨Z1811,Z5807,Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z6440 u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z4212,Z7444,Z357⟩,⟨Z1192,Z5393,Z1192,Z1192⟩,⟨Z1980,(R Z5960 u71 71),Z1980,Z1980⟩,⟨Z2787,Z6660,Z2787,Z2787⟩⟩,⟨⟨Z616,Z4877,(R Z7594 u122 122),Z616⟩,⟨Z1406,(R Z5558 u127 127),Z1406,Z1406⟩,⟨Z2206,(R Z6118 u71 71),Z2206,Z2206⟩,⟨Z3054,(R Z6896 u71 71),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5104,Z7801,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),(R Z5707 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z6284 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7035 u122 122) u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z188,Z3758,Z7295,Z188⟩,⟨(R (R Z1091 u69 69) u81 81),(R Z5291 u127 127),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1843,Z5829,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6490 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4743,(R Z7478 u125 125),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1232 96),(R Z5416 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2025 u71 71) u104 104),Z6008,(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨(R Z2837 u127 127),(R Z6698 u125 125),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4923,Z7654,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1452 96),Z5582,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,(R Z6154 u71 71),Z2236,Z2236⟩,⟨(R u57 Z3106 57),Z6932,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z925,(R Z5164 u127 127),(R Z7829 u125 125),Z925⟩,⟨(R u96 Z1652 96),Z5738,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z6322,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7085 u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3826,Z7368,Z247⟩,⟨Z1126,Z5332,Z1126,Z1126⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4778,Z7507,(R Z510 u73 73)⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2110,Z6040,Z2110,Z2110⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z6740 u71 71),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z706,(R Z5001 u127 127),(R Z7675 u122 122),Z706⟩,⟨(R u32 Z1523 32),(R Z5642 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6196,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,(R Z6968 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z969,Z5203,Z969,Z969⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5758,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6356,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3506,(R Z7112 u71 71),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R (R Z7134 u71 71) u122 122),(R u65 Z27 65)⟩,⟨Z980,Z5220,Z980,Z980⟩,⟨Z1752,Z5765,Z1752,Z1752⟩,⟨(R u48 Z2469 48),Z6372,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z267,Z3831,(R Z7376 u125 125),Z267⟩,⟨Z1133,Z5353,Z1133,Z1133⟩,⟨(R Z1922 u69 69),Z5857,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2726 113),(R Z6592 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,(R Z4783 u127 127),Z7525,Z522⟩,⟨(R u89 Z1335 89),Z5482,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6772,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z721,(R Z5035 u127 127),Z7683,Z721⟩,⟨(R u32 Z1535 32),(R Z5651 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6208,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z6977,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7157 u71 71) u125 125),(R u65 Z128 65)⟩,⟨Z1014,(R Z5246 u127 127),Z1014,Z1014⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5786,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u5 Z302 5),Z3875,Z7416,(R u5 Z302 5)⟩,⟨Z1164,Z5376,Z1164,Z1164⟩,⟨Z1959,Z5879,Z1959,Z1959⟩,⟨Z2774,Z6636,Z2774,Z2774⟩⟩,⟨⟨(R Z561 u73 73),(R Z4848 u127 127),(R Z7563 u125 125),(R Z561 u73 73)⟩,⟨(R u89 Z1390 89),Z5529,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2177,Z6096,Z2177,Z2177⟩,⟨Z3009,(R Z6866 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z749,Z5067,Z7769,Z749⟩,⟨(R u32 Z1579 32),Z5694,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z6248,Z2339,Z2339⟩,⟨Z3331,Z7016,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z177,Z3656,(R Z7269 u122 122),Z177⟩,⟨Z1034,Z5269,Z1034,Z1034⟩,⟨Z1817,(R Z5813 u127 127),Z1817,Z1817⟩,⟨(R u113 Z2614 113),Z6460,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z377,(R Z4588 u127 127),(R Z7458 u122 122),Z377⟩,⟨(R Z1199 u71 71),Z5404,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1990,Z5976,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6670 u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z622,(R Z4888 u127 127),Z7610,Z622⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R Z6132 u71 71),Z2218,Z2218⟩,⟨Z3068,Z6907,Z3068,Z3068⟩⟩,⟨⟨Z894,Z5138,Z7813,Z894⟩,⟨(R u32 Z1639 32),Z5717,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z6296,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3427,(R Z7053 u71 71),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z193,Z3763,Z7334,Z193⟩,⟨Z1102,Z5301,Z1102,Z1102⟩,⟨Z1852,(R Z5834 u127 127),Z1852,Z1852⟩,⟨Z2670,Z6548,Z2670,Z2670⟩⟩,⟨⟨Z499,Z4752,(R Z7486 u122 122),Z499⟩,⟨(R u96 Z1242 96),(R Z5430 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z6018 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2861,(R Z6712 u125 125),Z2861,Z2861⟩⟩,⟨⟨Z671,(R Z4936 u127 127),(R Z7659 u125 125),Z671⟩,⟨(R Z1487 u25 25),Z5603,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u48 Z2248 48),(R Z6164 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z6941,Z3115,Z3115⟩⟩,⟨⟨(R Z931 u81 81),(R Z5182 u127 127),(R Z7842 u125 125),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z6332,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R Z7090 u71 71),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3531,(R (R Z7142 u71 71) u122 122),(R u65 Z64 65)⟩,⟨(R Z985 u81 81),Z5225,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u112 Z2475 112),Z6380,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z288,Z3854,(R Z7387 u125 125),Z288⟩,⟨Z1143,Z5360,Z1143,Z1143⟩,⟨Z1931,(R Z5862 u127 127),Z1931,Z1931⟩,⟨Z2749,Z6602,Z2749,Z2749⟩⟩,⟨⟨Z543,Z4818,(R Z7536 u122 122),Z543⟩,⟨(R u89 Z1341 89),Z5486,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2150,Z6062,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z6808,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z736,Z5043,(R Z7687 u125 125),Z736⟩,⟨(R u96 Z1549 96),Z5666,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6216,Z2311,Z2311⟩,⟨Z3235,Z6992,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7166 u71 71) u125 125),Z141⟩,⟨Z1018,Z5254,Z1018,Z1018⟩,⟨Z1798,Z5792,Z1798,Z1798⟩,⟨(R u113 Z2551 113),Z6424,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u5 Z314 5),Z3879,Z7425,(R u5 Z314 5)⟩,⟨Z1168,Z5380,Z1168,Z1168⟩,⟨Z1970,Z5934,Z1970,Z1970⟩,⟨Z2780,Z6646,Z2780,Z2780⟩⟩,⟨⟨Z567,Z4863,Z7569,Z567⟩,⟨(R u89 Z1398 89),Z5538,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2185 u122 122),(R Z6104 u71 71),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3045,(R Z6886 u71 71),Z3045,Z3045⟩⟩,⟨⟨(R Z774 u71 71),(R Z5072 u127 127),Z7778,(R Z774 u71 71)⟩,⟨(R u96 Z1599 96),Z5698,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u125 125),Z6266,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,(R Z7021 u125 125),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z181,Z3675,(R Z7280 u122 122),Z181⟩,⟨Z1041,Z5280,Z1041,Z1041⟩,⟨Z1821,Z5819,Z1821,Z1821⟩,⟨Z2626,Z6468,Z2626,Z2626⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4708 u127 127),(R Z7467 u125 125),(R (R Z403 u71 71) u104 104)⟩,⟨(R u32 Z1210 32),Z5409,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z5992,Z1995,Z1995⟩,⟨Z2820,(R Z6680 u122 122),Z2820,Z2820⟩⟩,⟨⟨(R u5 Z633 5),(R Z4902 u127 127),Z7643,(R u5 Z633 5)⟩,⟨(R u32 Z1432 32),Z5572,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z6140 u71 71),Z2227,Z2227⟩,⟨Z3078,(R Z6916 u125 125),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5145,(R Z7817 u125 125),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5726,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6304,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R Z7068 u71 71),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3799,(R Z7340 u122 122),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z1860,Z5840,Z1860,Z1860⟩,⟨Z2674,(R Z6560 u122 122),Z2674,Z2674⟩⟩,⟨⟨Z503,Z4763,(R Z7498 u122 122),Z503⟩,⟨(R u89 Z1281 89),Z5458,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),(R Z6026 u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,Z6721,Z2866,Z2866⟩⟩,⟨⟨Z679,Z4947,(R Z7664 u122 122),Z679⟩,⟨Z1500,(R Z5616 u127 127),Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R (R Z6168 u71 71) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R Z6956 u122 122),Z3163,Z3163⟩⟩,⟨⟨Z936,(R Z5186 u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6340 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7100 u71 71),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7147 u71 71),(R u65 Z68 65)⟩,⟨Z990,Z5231,Z990,Z990⟩,⟨Z1760,Z5775,Z1760,Z1760⟩,⟨(R u112 Z2480 112),(R Z6392 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z292,Z3861,(R (R Z7396 u122 122) u125 125),Z292⟩,⟨Z1147,Z5368,Z1147,Z1147⟩,⟨Z1945,Z5866,Z1945,Z1945⟩,⟨(R (R Z2756 u50 50) u53 53),Z6614,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z547,(R Z4825 u127 127),Z7541,Z547⟩,⟨Z1360,Z5504,Z1360,Z1360⟩,⟨Z2158,Z6076,Z2158,Z2158⟩,⟨Z2962,(R Z6826 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z740,(R Z5056 u127 127),(R Z7745 u122 122),Z740⟩,⟨(R u96 Z1559 96),Z5674,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6226,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7000 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R (R Z7172 u71 71) u125 125),Z161⟩,⟨Z1023,Z5259,Z1023,Z1023⟩,⟨Z1808,Z5798,Z1808,Z1808⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3885,(R Z7431 u122 122),Z353⟩,⟨Z1185,(R Z5389 u127 127),Z1185,Z1185⟩,⟨(R Z1976 u104 104),Z5954,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2784,Z6654,Z2784,Z2784⟩⟩,⟨⟨Z593,Z4868,(R Z7577 u125 125),Z593⟩,⟨(R u89 Z1402 89),Z5547,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2203,(R Z6112 u71 71),Z2203,Z2203⟩,⟨(R Z3049 u121 121),(R Z6893 u71 71),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5091,(R Z7794 u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),(R Z5704 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6276,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,(R Z7030 u125 125),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z185,Z3716,(R Z7290 u122 122),Z185⟩,⟨Z1077,Z5287,Z1077,Z1077⟩,⟨Z1828,Z5826,Z1828,Z1828⟩,⟨Z2647,(R Z6482 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z471,(R Z4732 u127 127),(R Z7473 u125 125),Z471⟩,⟨(R u32 Z1219 32),Z5413,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z6002,Z2015,Z2015⟩,⟨(R Z2834 u127 127),(R Z6692 u122 122),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z648,Z4910,(R Z7651 u125 125),Z648⟩,⟨(R u96 Z1446 96),Z5577,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,(R Z6148 u71 71),Z2231,Z2231⟩,⟨(R Z3101 u122 122),Z6927,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z922,(R Z5156 u127 127),(R Z7826 u125 125),Z922⟩,⟨(R u96 Z1649 96),Z5730,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6316,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,(R Z7080 u71 71),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3821,(R Z7361 u125 125),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1122,(R Z5311 u127 127),Z1122,Z1122⟩,⟨(R Z1870 u104 104),Z5848,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨(R Z507 u73 73),Z4772,Z7504,(R Z507 u73 73)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5464,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R Z2890 u104 104),(R Z6728 u122 122),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z695,Z4996,(R Z7670 u122 122),Z695⟩,⟨(R Z1516 u125 125),Z5636,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2273 112),Z6182,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3177,Z6962,Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5196,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5751 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6348 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,(R Z7109 u71 71),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3614,(R Z7152 u71 71),Z87⟩,⟨Z995,Z5236,Z995,Z995⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6402,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z7408 u122 122),(R Z296 u69 69)⟩,⟨Z1159,(R Z5372 u127 127),Z1159,Z1159⟩,⟨Z1955,(R Z5870 u127 127),Z1955,Z1955⟩,⟨Z2769,Z6624,Z2769,Z2769⟩⟩,⟨⟨Z557,(R Z4837 u127 127),(R Z7549 u122 122),Z557⟩,⟨(R Z1381 u25 25),Z5513,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2166,Z6088,Z2166,Z2166⟩,⟨(R u57 Z3000 57),(R Z6860 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z745,Z5063,Z7752,Z745⟩,⟨(R u32 Z1575 32),Z5684,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7007,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3649,Z7211,Z173⟩,⟨Z1028,Z5264,Z1028,Z1028⟩,⟨Z1812,Z5809,Z1812,Z1812⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z4236,(R Z7450 u122 122),Z359⟩,⟨(R Z1195 u71 71),Z5394,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z1983,Z5964,Z1983,Z1983⟩,⟨Z2795,(R Z6662 u122 122),Z2795,Z2795⟩⟩,⟨⟨Z617,Z4879,(R Z7602 u122 122),Z617⟩,⟨Z1411,Z5559,Z1411,Z1411⟩,⟨Z2207,(R Z6120 u71 71),Z2207,Z2207⟩,⟨Z3055,(R (R Z6898 u71 71) u122 122),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5110,(R Z7802 u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5711,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6288,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z7036 u125 125),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z189,Z3759,Z7305,Z189⟩,⟨(R (R Z1093 u69 69) u81 81),Z5293,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1844,Z5830,Z1844,Z1844⟩,⟨Z2660,(R Z6492 u125 125),Z2660,Z2660⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4744,(R Z7480 u122 122),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1235 96),(R Z5417 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2026 u71 71) u104 104),Z6010,(R (R Z2026 u71 71) u104 104),(R (R Z2026 u71 71) u104 104)⟩,⟨(R Z2838 u127 127),(R Z6700 u125 125),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4926,Z7655,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),(R Z5583 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R Z6156 u71 71),Z2237,Z2237⟩,⟨Z3108,Z6933,Z3108,Z3108⟩⟩,⟨⟨Z926,Z5167,(R Z7830 u122 122),Z926⟩,⟨(R u96 Z1653 96),Z5739,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z6324,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R Z7086 u71 71),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3827,(R Z7369 u125 125),(R u5 Z249 5)⟩,⟨Z1127,Z5334,Z1127,Z1127⟩,⟨Z1900,Z5853,Z1900,Z1900⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z511,Z4779,Z7508,Z511⟩,⟨(R Z1328 u25 25),Z5477,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2130 u121 121),Z6042,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6741 u71 71),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z714,Z5007,(R Z7677 u125 125),Z714⟩,⟨(R u32 Z1531 32),(R Z5646 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6198,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3205 u122 122) u125 125),Z6969,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z970,Z5205,Z970,Z970⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5759,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6362,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3509,(R (R Z7115 u71 71) u122 122),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3519,(R (R Z7136 u71 71) u125 125),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z981,(R Z5221 u127 127),Z981,Z981⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨(R u48 Z2471 48),Z6374,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z284,Z3832,Z7381,Z284⟩,⟨Z1138,Z5357,Z1138,Z1138⟩,⟨(R Z1923 u69 69),(R Z5859 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2731 u125 125),Z6594,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z531,Z4794,Z7529,Z531⟩,⟨(R u89 Z1336 89),Z5483,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2144,Z6052,Z2144,Z2144⟩,⟨(R u57 Z2947 57),Z6777,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z723,Z5037,(R Z7684 u125 125),Z723⟩,⟨(R u96 Z1546 96),(R Z5652 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2292,Z6210,Z2292,Z2292⟩,⟨Z3226,(R Z6979 u122 122),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7160 u71 71) u122 122),(R u65 Z129 65)⟩,⟨Z1015,Z5247,Z1015,Z1015⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5787 u127 127),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3876,(R Z7420 u122 122),Z308⟩,⟨Z1165,Z5377,Z1165,Z1165⟩,⟨Z1960,Z5918,Z1960,Z1960⟩,⟨Z2775,Z6640,Z2775,Z2775⟩⟩,⟨⟨(R Z562 u73 73),Z4854,(R Z7564 u122 122),(R Z562 u73 73)⟩,⟨Z1394,(R Z5531 u127 127),Z1394,Z1394⟩,⟨Z2180,(R Z6098 u125 125),Z2180,Z2180⟩,⟨(R u57 Z3011 57),(R Z6868 u125 125),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z771 u71 71),Z5068,(R Z7773 u122 122),(R Z771 u71 71)⟩,⟨(R u32 Z1580 32),Z5695,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u125 125),Z6254,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z178,Z3658,(R Z7271 u125 125),Z178⟩,⟨Z1036,Z5272,Z1036,Z1036⟩,⟨Z1818,Z5814,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6462,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z378,(R Z4620 u127 127),Z7459,Z378⟩,⟨(R Z1200 u71 71),Z5405,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1991,Z5978,Z1991,Z1991⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6672 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u5 Z627 5),(R Z4893 u127 127),(R Z7611 u125 125),(R u5 Z627 5)⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R Z6134 u71 71),Z2219,Z2219⟩,⟨Z3074,Z6910,Z3074,Z3074⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5139,(R Z7814 u125 125),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1642 32),Z5720,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6298,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3428,(R Z7056 u71 71),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3764,Z7335,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1105,(R Z5302 u127 127),Z1105,Z1105⟩,⟨Z1854,Z5835,Z1854,Z1854⟩,⟨Z2671,Z6552,Z2671,Z2671⟩⟩,⟨⟨Z500,Z4757,(R (R Z7487 u122 122) u125 125),Z500⟩,⟨(R u96 Z1244 96),Z5448,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z6020 u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2862,(R Z6713 u71 71),Z2862,Z2862⟩⟩,⟨⟨Z676,Z4939,Z7660,Z676⟩,⟨(R Z1488 u25 25),Z5604,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2253 48),(R (R Z6165 u71 71) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3117 57),(R Z6943 u122 122),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z932 u81 81),Z5183,(R Z7848 u125 125),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6334,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3489,(R (R Z7092 u71 71) u122 122),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3533,(R (R Z7144 u71 71) u125 125),(R u65 Z65 65)⟩,⟨(R Z986 u81 81),Z5227,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1757,Z5771,Z1757,Z1757⟩,⟨(R u112 Z2476 112),Z6384,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z289,Z3858,Z7393,Z289⟩,⟨Z1144,(R Z5362 u127 127),Z1144,Z1144⟩,⟨Z1934,Z5863,Z1934,Z1934⟩,⟨Z2750,Z6604,Z2750,Z2750⟩⟩,⟨⟨Z544,Z4820,Z7537,Z544⟩,⟨Z1347,(R Z5487 u127 127),Z1347,Z1347⟩,⟨Z2153,Z6064,Z2153,Z2153⟩,⟨(R u57 Z2953 57),Z6810,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,(R Z5046 u127 127),Z7733,Z737⟩,⟨(R u96 Z1556 96),Z5668,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6218,Z2312,Z2312⟩,⟨Z3264,Z6994,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3635,(R (R Z7169 u71 71) u125 125),Z158⟩,⟨Z1019,Z5255,Z1019,Z1019⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u5 Z315 5),Z3880,Z7427,(R u5 Z315 5)⟩,⟨Z1175,(R Z5381 u127 127),Z1175,Z1175⟩,⟨(R Z1971 u104 104),Z5938,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,Z6648,Z2781,Z2781⟩⟩,⟨⟨Z588,Z4865,Z7570,Z588⟩,⟨(R u89 Z1399 89),(R Z5541 u127 127),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2188 u122 122),(R Z6106 u71 71),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3046 u121 121) u127 127),(R Z6887 u71 71),(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R Z775 u71 71),Z5077,(R Z7779 u122 122),(R Z775 u71 71)⟩,⟨(R u96 Z1600 96),Z5699,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u125 125),Z6268,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,(R Z7026 u125 125),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z182,Z3677,(R Z7282 u125 125),Z182⟩,⟨Z1042,(R Z5284 u127 127),Z1042,Z1042⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4716,Z7468,(R (R Z404 u71 71) u104 104)⟩,⟨(R u32 Z1215 32),Z5410,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z5996,Z1996,Z1996⟩,⟨Z2823,Z6684,Z2823,Z2823⟩⟩,⟨⟨Z634,(R Z4903 u127 127),Z7644,Z634⟩,⟨(R u96 Z1440 96),Z5573,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R Z6142 u71 71),Z2228,Z2228⟩,⟨Z3086,Z6919,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5146,(R Z7820 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5727,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6310,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7070 u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3800,Z7341,(R u5 (R u1 Z205 1) 5)⟩,⟨Z1116,(R Z5306 u127 127),Z1116,Z1116⟩,⟨(R Z1865 u104 104),(R Z5842 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2675,Z6564,Z2675,Z2675⟩⟩,⟨⟨Z504,Z4768,(R Z7500 u125 125),Z504⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5459,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),(R Z6028 u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2867,Z6722,Z2867,Z2867⟩⟩,⟨⟨Z680,Z4971,Z7665,Z680⟩,⟨(R u89 Z1503 89),(R Z5624 u127 127),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),Z6170,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,Z6957,Z3165,Z3165⟩⟩,⟨⟨Z941,(R Z5189 u127 127),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),Z6342,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R (R Z7104 u71 71) u122 122),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7149 u71 71) u122 122),(R u65 Z69 65)⟩,⟨Z991,Z5232,Z991,Z991⟩,⟨Z1761,Z5776,Z1761,Z1761⟩,⟨(R u112 Z2482 112),Z6396,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z293,Z3862,(R Z7397 u125 125),Z293⟩,⟨Z1148,Z5369,Z1148,Z1148⟩,⟨Z1946,(R Z5867 u127 127),Z1946,Z1946⟩,⟨(R (R Z2759 u50 50) u53 53),Z6616,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z4830,(R Z7543 u122 122),Z548⟩,⟨Z1368,(R Z5505 u127 127),Z1368,Z1368⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨Z2965,(R Z6828 u125 125),Z2965,Z2965⟩⟩,⟨⟨Z741,Z5058,Z7746,Z741⟩,⟨(R u96 Z1560 96),(R Z5679 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2317,Z6228,Z2317,Z2317⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7002,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3642,(R Z7187 u125 125),(R (R Z162 u2 2) u3 3)⟩,⟨Z1024,Z5260,Z1024,Z1024⟩,⟨Z1809,(R Z5801 u127 127),Z1809,Z1809⟩,⟨(R Z2574 u122 122),Z6436,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z354,Z3886,Z7432,Z354⟩,⟨Z1187,Z5391,Z1187,Z1187⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨Z2785,Z6656,Z2785,Z2785⟩⟩,⟨⟨Z605,(R Z4875 u127 127),Z7589,Z605⟩,⟨Z1403,Z5548,Z1403,Z1403⟩,⟨Z2204,(R Z6114 u71 71),Z2204,Z2204⟩,⟨(R (R Z3051 u121 121) u127 127),(R Z6894 u71 71),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R (R Z7795 u122 122) u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5705,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6280,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7032,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z186,Z3741,(R (R Z7291 u122 122) u125 125),Z186⟩,⟨Z1083,Z5288,Z1083,Z1083⟩,⟨Z1834,(R Z5827 u127 127),Z1834,Z1834⟩,⟨Z2648,(R Z6484 u122 122),Z2648,Z2648⟩⟩,⟨⟨Z472,Z4733,(R Z7476 u122 122),Z472⟩,⟨(R u32 Z1221 32),(R Z5414 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z6004,Z2017,Z2017⟩,⟨(R Z2835 u127 127),Z6694,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z654,Z4916,Z7652,Z654⟩,⟨(R u96 Z1450 96),(R Z5580 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,(R Z6150 u71 71),Z2234,Z2234⟩,⟨Z3103,(R Z6929 u122 122),Z3103,Z3103⟩⟩,⟨⟨Z923,Z5157,(R Z7827 u122 122),Z923⟩,⟨(R u96 Z1650 96),(R Z5731 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z6318,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R (R Z7081 u71 71) u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3823,Z7362,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1124,(R Z5312 u127 127),Z1124,Z1124⟩,⟨Z1871,(R Z5849 u127 127),Z1871,Z1871⟩,⟨Z2679,Z6572,Z2679,Z2679⟩⟩,⟨⟨(R Z508 u73 73),Z4773,Z7505,(R Z508 u73 73)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z5472 u127 127),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,Z6036,Z2084,Z2084⟩,⟨(R Z2891 u104 104),(R Z6734 u71 71),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z697,Z4998,Z7671,Z697⟩,⟨(R u32 Z1521 32),(R Z5637 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6184,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z6963,Z3181,Z3181⟩⟩,⟨⟨Z967,Z5197,Z967,Z967⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5752 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),Z6350,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,(R Z7110 u71 71),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3615,(R Z7153 u71 71),(R u65 Z116 65)⟩,⟨Z997,Z5239,Z997,Z997⟩,⟨Z1770,Z5780,Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6404,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3868,Z7409,(R Z297 u69 69)⟩,⟨Z1160,Z5373,Z1160,Z1160⟩,⟨Z1956,(R Z5871 u127 127),Z1956,Z1956⟩,⟨Z2770,(R Z6626 u125 125),Z2770,Z2770⟩⟩,⟨⟨Z558,Z4839,Z7550,Z558⟩,⟨(R Z1383 u25 25),(R Z5520 u127 127),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2167,(R Z6090 u122 122),Z2167,Z2167⟩,⟨(R u57 Z3002 57),Z6861,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z746,Z5064,(R Z7753 u125 125),Z746⟩,⟨(R u32 Z1576 32),(R Z5686 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨Z3318,(R Z7008 u125 125),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3651,Z7219,Z174⟩,⟨Z1029,Z5265,Z1029,Z1029⟩,⟨Z1813,(R Z5810 u127 127),Z1813,Z1813⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,(R Z4512 u127 127),Z7451,Z360⟩,⟨Z1196,Z5395,Z1196,Z1196⟩,⟨Z1984,Z5968,Z1984,Z1984⟩,⟨Z2796,(R Z6664 u122 122),Z2796,Z2796⟩⟩,⟨⟨Z618,Z4880,Z7606,Z618⟩,⟨(R u32 Z1414 32),Z5560,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R Z6122 u71 71),Z2209,Z2209⟩,⟨Z3056,(R Z6899 u71 71),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5116,(R Z7805 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5712,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6290 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R Z7047 u71 71),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z190,Z3760,(R Z7306 u125 125),Z190⟩,⟨(R (R Z1094 u69 69) u81 81),(R Z5297 u127 127),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1846,(R Z5831 u127 127),Z1846,Z1846⟩,⟨Z2664,Z6536,Z2664,Z2664⟩⟩,⟨⟨Z496,Z4746,(R Z7483 u122 122),Z496⟩,⟨(R u96 Z1236 96),Z5420,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2027 u71 71) u104 104),Z6012,(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R Z2839 u127 127),(R Z6704 u122 122),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z667 u73 73),Z4929,Z7656,(R Z667 u73 73)⟩,⟨(R u96 Z1458 96),(R Z5585 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R (R Z6158 u71 71) u122 122),Z2238,Z2238⟩,⟨Z3109,Z6934,Z3109,Z3109⟩⟩,⟨⟨Z927,(R Z5171 u127 127),(R (R Z7831 u122 122) u125 125),Z927⟩,⟨(R u96 Z1654 96),Z5740,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z6326,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3458,(R Z7087 u71 71),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3828,Z7371,Z261⟩,⟨Z1128,Z5336,Z1128,Z1128⟩,⟨Z1911,Z5854,Z1911,Z1911⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4780,(R Z7509 u122 122),Z512⟩,⟨(R Z1329 u25 25),Z5478,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6044,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z6745 u71 71) u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z715,Z5015,(R Z7679 u122 122),Z715⟩,⟨(R u32 Z1532 32),Z5647,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6200,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z6970 u125 125),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z971,(R Z5207 u127 127),Z971,Z971⟩,⟨Z1749,(R Z5760 u127 127),Z1749,Z1749⟩,⟨(R u48 Z2462 48),Z6364,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,(R Z7116 u71 71),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3521,(R Z7137 u71 71),(R u65 Z62 65)⟩,⟨(R Z983 u81 81),Z5223,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R Z5767 u127 127),Z1754,Z1754⟩,⟨(R u112 Z2472 112),Z6376,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z285,Z3842,(R Z7382 u125 125),Z285⟩,⟨Z1140,Z5358,Z1140,Z1140⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4796,Z7532,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z5484,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨(R u57 Z2949 57),(R Z6778 u125 125),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,(R Z5041 u127 127),(R Z7685 u122 122),Z724⟩,⟨(R u96 Z1547 96),Z5658,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3232,Z6980,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7162 u71 71) u125 125),(R u65 Z130 65)⟩,⟨Z1016,Z5252,Z1016,Z1016⟩,⟨Z1796,(R Z5788 u127 127),Z1796,Z1796⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6420,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z309,Z3877,Z7421,Z309⟩,⟨Z1166,Z5378,Z1166,Z1166⟩,⟨Z1968,Z5922,Z1968,Z1968⟩,⟨Z2776,(R Z6642 u122 122),Z2776,Z2776⟩⟩,⟨⟨(R Z564 u73 73),Z4860,(R (R Z7565 u122 122) u125 125),(R Z564 u73 73)⟩,⟨Z1395,Z5534,Z1395,Z1395⟩,⟨(R Z2183 u122 122),(R Z6100 u125 125),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,(R Z6873 u125 125),Z3018,Z3018⟩⟩,⟨⟨(R Z772 u71 71),Z5069,Z7774,(R Z772 u71 71)⟩,⟨(R u32 Z1581 32),Z5696,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z6260,Z2343,Z2343⟩,⟨Z3335,(R Z7019 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z179,Z3660,(R Z7275 u122 122),Z179⟩,⟨Z1037,Z5274,Z1037,Z1037⟩,⟨Z1819,(R Z5815 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6464,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z379,Z4632,(R Z7460 u125 125),Z379⟩,⟨(R u32 Z1203 32),(R Z5407 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z5980,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z6676,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z628,Z4896,(R Z7615 u122 122),Z628⟩,⟨(R u32 Z1430 32),(R Z5565 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R Z6136 u71 71),Z2223,Z2223⟩,⟨Z3075,Z6912,Z3075,Z3075⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5143,(R Z7815 u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5721,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6300,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3430,(R Z7060 u71 71),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3793,Z7336,(R u5 (R u1 Z199 1) 5)⟩,⟨Z1108,Z5303,Z1108,Z1108⟩,⟨Z1858,(R Z5836 u127 127),Z1858,Z1858⟩,⟨Z2672,Z6556,Z2672,Z2672⟩⟩,⟨⟨Z501,Z4760,(R Z7488 u125 125),Z501⟩,⟨(R u96 Z1245 96),(R Z5453 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6022,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,Z6715,Z2864,Z2864⟩⟩,⟨⟨Z677,Z4940,Z7661,Z677⟩,⟨(R u89 Z1497 89),Z5608,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2254 48),(R (R Z6166 u71 71) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3118 57),Z6944,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z933 u81 81),Z5184,(R (R Z7852 u122 122) u125 125),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),Z6336,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R Z7093 u71 71),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3564,(R Z7145 u71 71),(R u65 Z66 65)⟩,⟨(R Z988 u81 81),Z5229,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1758,(R Z5773 u127 127),Z1758,Z1758⟩,⟨(R u112 Z2477 112),Z6388,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z290,Z3859,(R Z7394 u125 125),Z290⟩,⟨Z1145,Z5363,Z1145,Z1145⟩,⟨Z1941,Z5864,Z1941,Z1941⟩,⟨Z2754,Z6608,Z2754,Z2754⟩⟩,⟨⟨Z545,Z4822,(R Z7538 u125 125),Z545⟩,⟨Z1350,Z5494,Z1350,Z1350⟩,⟨Z2155,Z6066,Z2155,Z2155⟩,⟨Z2958,(R Z6815 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z738,(R Z5053 u127 127),Z7734,Z738⟩,⟨(R u96 Z1557 96),Z5669,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6220,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6998 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3637,(R (R Z7170 u71 71) u122 122),Z159⟩,⟨Z1021,(R Z5257 u127 127),Z1021,Z1021⟩,⟨Z1800,Z5794,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u5 Z316 5),Z3881,Z7428,(R u5 Z316 5)⟩,⟨Z1178,Z5386,Z1178,Z1178⟩,⟨(R Z1972 u104 104),(R Z5942 u122 122),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,(R Z6650 u125 125),Z2782,Z2782⟩⟩,⟨⟨Z590,Z4866,Z7571,Z590⟩,⟨(R u89 Z1400 89),Z5543,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,(R Z6108 u71 71),Z2189,Z2189⟩,⟨(R (R Z3047 u121 121) u127 127),(R Z6888 u71 71),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z777,Z5083,Z7780,Z777⟩,⟨(R u96 Z1601 96),(R Z5701 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u125 125),Z6272,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7028 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z183,Z3708,(R Z7287 u122 122),Z183⟩,⟨(R (R Z1064 u17 17) u53 53),Z5285,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1825,Z5824,Z1825,Z1825⟩,⟨Z2645,Z6476,Z2645,Z2645⟩⟩,⟨⟨(R Z405 u104 104),(R Z4720 u127 127),(R Z7471 u122 122),(R Z405 u104 104)⟩,⟨(R u32 Z1216 32),(R Z5411 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z5998,Z1997,Z1997⟩,⟨Z2829,(R Z6686 u125 125),Z2829,Z2829⟩⟩,⟨⟨(R u5 Z638 5),Z4904,(R Z7649 u122 122),(R u5 Z638 5)⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z6144 u71 71),Z2229,Z2229⟩,⟨Z3087,Z6922,Z3087,Z3087⟩⟩,⟨⟨Z920,(R Z5147 u127 127),(R Z7822 u125 125),Z920⟩,⟨(R u96 Z1647 96),Z5728,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6312,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R Z7075 u71 71),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3813,(R Z7342 u125 125),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1119,Z5308,Z1119,Z1119⟩,⟨(R Z1866 u104 104),Z5844,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2676,(R Z6566 u125 125),Z2676,Z2676⟩⟩,⟨⟨Z505,Z4770,Z7502,Z505⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5460,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),(R Z6030 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2873,Z6724,Z2873,Z2873⟩⟩,⟨⟨Z692,Z4973,(R Z7666 u125 125),Z692⟩,⟨(R u89 Z1504 89),Z5630,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),Z6172,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R Z6958 u125 125),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5191 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1712,(R Z5749 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6344,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,(R (R Z7106 u71 71) u125 125),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7150 u71 71),(R u65 Z70 65)⟩,⟨Z992,Z5233,Z992,Z992⟩,⟨Z1762,Z5777,Z1762,Z1762⟩,⟨(R u112 Z2483 112),(R Z6398 u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3863,Z7399,(R Z294 u69 69)⟩,⟨Z1154,Z5370,Z1154,Z1154⟩,⟨Z1948,(R Z5868 u127 127),Z1948,Z1948⟩,⟨Z2763,(R Z6618 u122 122),Z2763,Z2763⟩⟩,⟨⟨Z555,Z4831,Z7544,Z555⟩,⟨Z1377,(R Z5507 u127 127),Z1377,Z1377⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨(R Z2972 u50 50),Z6840,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z742,Z5059,(R Z7747 u125 125),Z742⟩,⟨Z1572,Z5681,Z1572,Z1572⟩,⟨Z2326,(R Z6230 u125 125),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7004,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3644,(R Z7199 u122 122),(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z1810,Z5803,Z1810,Z1810⟩,⟨(R u113 Z2602 113),(R Z6438 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z4148,(R Z7433 u125 125),Z356⟩,⟨Z1189,Z5392,Z1189,Z1189⟩,⟨Z1978,(R Z5958 u71 71),Z1978,Z1978⟩,⟨Z2786,Z6658,Z2786,Z2786⟩⟩,⟨⟨Z614,Z4876,Z7591,Z614⟩,⟨Z1404,(R Z5550 u127 127),Z1404,Z1404⟩,⟨Z2205,(R Z6116 u71 71),Z2205,Z2205⟩,⟨Z3052,(R Z6895 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R Z7800 u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5706 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R Z6282 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z7034 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z187,Z3756,(R Z7292 u125 125),Z187⟩,⟨(R (R Z1089 u69 69) u81 81),Z5289,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1839,Z5828,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),Z6488,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z475,Z4734,Z7477,Z475⟩,⟨(R u96 Z1229 96),Z5415,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u104 104),Z6006,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2836,Z6696,Z2836,Z2836⟩⟩,⟨⟨Z660,Z4921,Z7653,Z660⟩,⟨(R u96 Z1451 96),Z5581,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,(R Z6152 u71 71),Z2235,Z2235⟩,⟨(R Z3104 u122 122),(R Z6931 u125 125),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z924,Z5160,Z7828,Z924⟩,⟨(R u96 Z1651 96),Z5733,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6320,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R Z7083 u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3824,Z7363,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1125,Z5330,Z1125,Z1125⟩,⟨Z1873,(R Z5851 u127 127),Z1873,Z1873⟩,⟨Z2680,Z6576,Z2680,Z2680⟩⟩,⟨⟨(R Z509 u73 73),Z4774,Z7506,(R Z509 u73 73)⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨(R u57 Z2086 57),Z6038,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2892 u104 104),(R Z6736 u71 71),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z702,Z4999,(R Z7672 u125 125),Z702⟩,⟨(R u32 Z1522 32),Z5638,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6194,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z6964,Z3182,Z3182⟩⟩,⟨⟨Z968,Z5202,Z968,Z968⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5757,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6352,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R Z7111 u71 71),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7155 u71 71) u122 122),(R u65 Z117 65)⟩,⟨Z999,Z5240,Z999,Z999⟩,⟨(R (R Z1787 u3 3) u33 33),Z5784,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2509 113),Z6410,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z7410 u125 125),(R Z298 u69 69)⟩,⟨Z1161,Z5374,Z1161,Z1161⟩,⟨Z1957,(R Z5872 u127 127),Z1957,Z1957⟩,⟨Z2772,(R Z6628 u125 125),Z2772,Z2772⟩⟩,⟨⟨(R Z559 u73 73),Z4843,(R Z7551 u125 125),(R Z559 u73 73)⟩,⟨(R u89 Z1388 89),Z5524,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2169,(R Z6092 u122 122),Z2169,Z2169⟩,⟨Z3005,(R Z6862 u125 125),Z3005,Z3005⟩⟩,⟨⟨Z747,Z5065,(R (R Z7767 u122 122) u125 125),Z747⟩,⟨(R u32 Z1577 32),(R Z5692 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,Z6240,Z2334,Z2334⟩,⟨Z3326,(R Z7013 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3653,(R Z7237 u125 125),Z175⟩,⟨Z1030,Z5266,Z1030,Z1030⟩,⟨Z1814,Z5811,Z1814,Z1814⟩,⟨(R u113 Z2612 113),(R Z6448 u125 125),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,Z4536,Z7453,Z366⟩,⟨(R Z1197 u71 71),(R Z5396 u127 127),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z1988,Z5970,Z1988,Z1988⟩,⟨Z2797,Z6666,Z2797,Z2797⟩⟩,⟨⟨(R u5 Z620 5),Z4881,Z7608,(R u5 Z620 5)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,(R Z6124 u71 71),Z2211,Z2211⟩,⟨Z3066,(R (R Z6900 u71 71) u125 125),Z3066,Z3066⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5127,(R Z7807 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5713,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R Z6292 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3418,(R (R Z7050 u71 71) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z191,Z3761,Z7324,Z191⟩,⟨Z1095,Z5298,Z1095,Z1095⟩,⟨Z1847,Z5832,Z1847,Z1847⟩,⟨Z2666,Z6540,Z2666,Z2666⟩⟩,⟨⟨Z497,(R Z4750 u127 127),Z7484,Z497⟩,⟨(R u96 Z1238 96),Z5423,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2028 u71 71) u104 104),Z6014,(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨Z2840,(R (R Z6706 u122 122) u125 125),Z2840,Z2840⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4932,(R Z7657 u122 122),(R (R Z669 u69 69) u73 73)⟩,⟨Z1466,(R Z5586 u127 127),Z1466,Z1466⟩,⟨Z2240,(R (R Z6160 u71 71) u122 122),Z2240,Z2240⟩,⟨(R u57 Z3111 57),Z6939,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z929,(R Z5177 u127 127),(R Z7832 u125 125),Z929⟩,⟨(R u96 Z1655 96),Z5741,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z6328,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7088 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3829,(R Z7374 u122 122),Z262⟩,⟨Z1129,Z5337,Z1129,Z1129⟩,⟨(R Z1919 u69 69),Z5855,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4781,Z7510,Z518⟩,⟨(R Z1330 u25 25),Z5479,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6046,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z6747 u71 71) u125 125),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z719,(R Z5020 u127 127),(R Z7681 u125 125),Z719⟩,⟨(R u32 Z1533 32),Z5648,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6202,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3207 u122 122) u125 125),Z6973,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z972,Z5211,Z972,Z972⟩,⟨Z1750,Z5762,Z1750,Z1750⟩,⟨(R u48 Z2465 48),Z6366,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,(R (R Z7117 u71 71) u125 125),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40531 ok40531)
