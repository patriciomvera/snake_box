import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s14061 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 801715503818375176) (lf 155653) (lf 155653)) (lf 101717107957927) (lf 8255135803) (lf 810727102596153360)) (node (node (lf 3422724115) (lf 108858899480588) (lf 3422724115) (lf 3422724115)) (lf 2105533) (lf 3293453) (lf 14362001452)) (node (node (lf 10738704538) (lf 891813885987192868) (lf 10738704538) (lf 10738704538)) (lf 1567320846489067610) (lf 3227987) (lf 9150512897748741242926)) (node (node (lf 24741897609229) (lf 1044938474623041596) (lf 24741897609229) (lf 24741897609229)) (lf 13429734148749317144620) (lf 1134996725959720976) (lf 122608834625572))) (node (node (node (lf 2617319431) (lf 846751503984590856) (lf 2617319431) (lf 2617319431)) (lf 101717107974297) (lf 114852675792889672121417788) (lf 10201137176)) (node (node (lf 1237015) (lf 801734195516096532) (lf 1237015) (lf 1237015)) (lf 180326886875206) (lf 3522845) (lf 117659824472116)) (node (node (lf 1269911) (lf 7785234468) (lf 1269911) (lf 1269911)) (lf 843877) (lf 3162467) (lf 8855419042361449857082)) (node (lf 11745419407) (lf 1657386792662171752) (lf 1335368) (lf 122606955675690))) (node (node (node (lf 83572548509830) (lf 108856349065228) (lf 83572548509830) (lf 83572548509830)) (lf 102816351084699) (lf 2105567) (lf 9298140881439586730008)) (node (node (lf 1253401) (lf 103360267517972) (lf 1253401) (lf 1253401)) (lf 1974417) (lf 3260715) (lf 16107044936)) (node (node (lf 10805780625) (lf 828755797172748330) (lf 10805780625) (lf 10805780625)) (lf 7449944167) (lf 3506545) (lf 1004411577682149384)) (node (lf 6863008549520194945170) (lf 13724918087124272316468) (lf 1008905283517022260) (lf 127558314950730))) (node (node (node (lf 1140973575) (lf 1044928579017981964) (lf 1140973575) (lf 1140973575)) (lf 68723570810925) (lf 17249018097) (lf 8264952078723155656732)) (node (node (lf 85232590957988797898440714) (lf 828755793682972708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16711868569) (lf 3350935) (lf 138553498501216)) (node (node (lf 1368103) (lf 1044932977870307378) (lf 1368103) (lf 1368103)) (lf 66528037642313) (lf 3473789) (lf 14966161420)) (node (lf 33538930286629) (lf 2039929) (lf 6641512492847125954576) (lf 14966227052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 74774038741000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 828762948696850582) (lf 16980598971) (lf 8855247882485865283600)) (node (node (lf 15944596496403) (lf 127550597431308) (lf 15944596496403) (lf 15944596496403)) (lf 581699) (lf 3457297) (lf 16643981356)) (node (node (lf 12617777309) (lf 1044936275599491108) (lf 12617777309) (lf 12617777309)) (lf 778327) (lf 3424599) (lf 9297996781644673400884)) (node (node (lf 59926403964941) (lf 108858899660870) (lf 59926403964941) (lf 59926403964941)) (lf 7449927727) (lf 1080953530968047640) (lf 14966161444))) (node (node (node (lf 11208302727) (lf 2416082956) (lf 11208302727) (lf 11208302727)) (lf 16711622837) (lf 16980590780) (lf 131951596797976)) (node (node (lf 5838675991) (lf 846774590507466772) (lf 5838675991) (lf 5838675991)) (lf 12175256455500754599946) (lf 3522847) (lf 136351522422836)) (node (node (lf 1826967) (lf 127550597431332) (lf 1826967) (lf 1826967)) (lf 1925351) (lf 3342691) (lf 1135030259721961544)) (node (lf 1071952929991475342) (lf 1974511) (lf 16107462768) (lf 122607895134264))) (node (node (node (lf 2885787659) (lf 7248052236) (lf 2885787659) (lf 2885787659)) (lf 1126003273486450858) (lf 2023663) (lf 98966515908636)) (node (node (lf 10330428900450345598984) (lf 7785234452) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12470512453668770955282) (lf 3506479) (lf 131955220676686)) (node (node (lf 1335331) (lf 93466273742890) (lf 1335331) (lf 1335331)) (lf 7986798663) (lf 3309941) (lf 122604674252808)) (node (lf 8929061901273685835922) (lf 8121147507) (lf 1008908582051905594) (lf 14966227018))) (node (node (node (lf 13892968591) (lf 1044932977064558604) (lf 13892968591) (lf 13892968591)) (lf 12685107357) (lf 3219847) (lf 1008892084880998428)) (node (node (lf 12550627475) (lf 93464662720548) (lf 12550627475) (lf 12550627475)) (lf 16711950489) (lf 3457353) (lf 95662343831596)) (node (node (lf 1035927981531652258) (lf 101161244377144) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16644907238) (lf 89619861889040) (lf 122606686879764)) (node (lf 64325255864357) (lf 113643749955258445950943288) (lf 98965710602256) (lf 828737101985054728)))) (node (node (node (node (lf 1204363) (lf 6936777487219280986120) (lf 1204363) (lf 1204363)) (lf 1107986125593821334) (lf 2072701) (lf 8043483061248158040088)) (node (node (lf 29138736029701) (lf 101158828146708) (lf 29138736029701) (lf 29138736029701)) (lf 47834058006599) (lf 3277077) (lf 113261375242286)) (node (node (lf 221207) (lf 103359059558436) (lf 221207) (lf 221207)) (lf 1827031) (lf 3318163) (lf 9298086853637220974644)) (node (lf 59927477723149) (lf 16175194287) (lf 1008895937198424092) (lf 1004406082137194534))) (node (node (node (lf 11208417415) (lf 127550328307724) (lf 11208417415) (lf 11208417415)) (lf 94905178124558541550665754) (lf 1056879) (lf 1008889885857513496)) (node (node (lf 12282175639) (lf 97864319909908) (lf 12282175639) (lf 12282175639)) (lf 12322920488879339913230) (lf 3260709) (lf 131953610063926)) (node (node (lf 6509830173) (lf 828753595867791398) (lf 6509830173) (lf 6509830173)) (lf 133056612319394) (lf 3178861) (lf 9298167932724164952142)) (node (lf 1466419) (lf 7852679251) (lf 98966985670700) (lf 1004411581171810364))) (node (node (node (lf 11476885643) (lf 846767993437601804) (lf 11476885643) (lf 11476885643)) (lf 1548349) (lf 8658067569) (lf 117658213859356)) (node (node (lf 12416458905) (lf 127551134302228) (lf 12416458905) (lf 12416458905)) (lf 14430036119) (lf 3424567) (lf 131955757547606)) (node (node (lf 417827) (lf 828760194145517618) (lf 417827) (lf 417827)) (lf 15638257831) (lf 3449251) (lf 122606686879756)) (node (lf 31339638579221) (lf 7986798647) (lf 963883580894396494) (lf 14966161490))) (node (node (node (lf 1224996691971784716) (lf 101161244229644) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 16980091061) (lf 3293443) (lf 8265105201110486532124)) (node (node (lf 33537050976269) (lf 828760191729549348) (lf 33537050976269) (lf 33537050976269)) (lf 104576584825608357357895706) (lf 3260747) (lf 1080962874132037676)) (node (node (lf 32438747504683) (lf 101162318184504) (lf 32438747504683) (lf 32438747504683)) (lf 7181262891) (lf 10939924496) (lf 14965948436)) (node (lf 64325524299797) (lf 13872528070710125199416) (lf 131951059927056) (lf 74774038544392)))) (node (node (node (node (lf 2483101701) (lf 8560117987306438590472) (lf 2483101701) (lf 2483101701)) (lf 66524279136281) (lf 68726792364093) (lf 95667712540696)) (node (node (lf 10182836931263069331474) (lf 127550328438804) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 126457663250566) (lf 3522841) (lf 100067638165556)) (node (node (lf 1319067) (lf 103361341259812) (lf 1319067) (lf 1319067)) (lf 1585320401457348640) (lf 3473761) (lf 9298140896832749518900)) (node (lf 11142328850567594819598) (lf 62129856946281) (lf 11678277678) (lf 122606687322150))) (node (node (node (lf 13745036271623) (lf 93461307228172) (lf 13745036271623) (lf 13745036271623)) (lf 138001394393267) (lf 115457138689183988937637950) (lf 1134990677303164952)) (node (node (lf 12282159239) (lf 1044936275599491092) (lf 12282159239) (lf 12282159239)) (lf 1974479) (lf 3260711) (lf 136351925076026)) (node (node (lf 10805813401) (lf 91266713534502) (lf 10805813401) (lf 10805813401)) (lf 7852630117) (lf 3408241) (lf 122606687084582)) (node (lf 63225878470707) (lf 68727329415221) (lf 123156241842220) (lf 122608835002438))) (node (node (node (lf 24740957921293) (lf 91267250044940) (lf 24740957921293) (lf 24740957921293)) (lf 33539064438813) (lf 8657969249) (lf 136349911810076)) (node (node (lf 3959660571) (lf 828753594659684388) (lf 3959660571) (lf 3959660571)) (lf 2040023) (lf 3359035) (lf 136354072559706)) (node (node (lf 10773348927599370608674) (lf 891810590539431986) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 16577781927) (lf 3187075) (lf 14965948428)) (node (lf 64325524299827) (lf 16577880247) (lf 1008926174237950042) (lf 7785406556))) (node (node (node (lf 1187977) (lf 1044938474622779404) (lf 1187977) (lf 1187977)) (lf 516151) (lf 3293449) (lf 12214255660)) (node (node (lf 85835946946058649289785356) (lf 1044932977064558628) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68725987057755) (lf 3440975) (lf 138546787188780)) (node (node (lf 1053937981793255562) (lf 1044936275868319800) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 68726792478765) (lf 927831143100301328) (lf 14966226964)) (node (lf 12617949362) (lf 16712016057) (lf 1008885487811002384) (lf 846751500763037704))))) (node (node (node (node (node (lf 155655) (lf 828737101985251336) (lf 155655) (lf 155655)) (lf 101717107957911) (lf 16980599027) (lf 7600869285471334072336)) (node (node (lf 5570207763) (lf 7248429068) (lf 5570207763) (lf 5570207763)) (lf 1515681) (lf 3375377) (lf 14630469676)) (node (node (lf 103364831715482) (lf 101160036270116) (lf 103364831715482) (lf 103364831715482)) (lf 1826911) (lf 3277139) (lf 8855256909476329340980)) (node (node (lf 59926403964965) (lf 103361878392892) (lf 59926403964965) (lf 59926403964965)) (lf 13429788191944845590572) (lf 10939990040) (lf 14965882916))) (node (node (node (lf 4765048839) (lf 846751504521461768) (lf 4765048839) (lf 4765048839)) (lf 12416639129) (lf 17181942010) (lf 113259898847256)) (node (node (lf 1677910035) (lf 93465736462356) (lf 1677910035) (lf 1677910035)) (lf 1477237857281687560) (lf 3359007) (lf 119858847760436)) (node (node (lf 1269903) (lf 7248429092) (lf 1269903) (lf 1269903)) (lf 942183) (lf 3228003) (lf 1008926169741606984)) (node (lf 16040452263) (lf 1657395039200723052) (lf 13825761358) (lf 122607492546610))) (node (node (node (lf 9664798854) (lf 5503221772) (lf 9664798854) (lf 9664798854)) (lf 138001260109995) (lf 2056439) (lf 9298167903037351002136)) (node (node (lf 31337759285257) (lf 103361341259796) (lf 31337759285257) (lf 31337759285257)) (lf 131956429406352) (lf 3309867) (lf 16643981384)) (node (node (lf 1319065) (lf 846770195682263082) (lf 1319065) (lf 1319065)) (lf 7986815079) (lf 3539313) (lf 122604673908744)) (node (lf 8929061901273753084066) (lf 13724936101522781798452) (lf 927841589735833654) (lf 7248535626))) (node (node (node (lf 3154255887) (lf 93465736462348) (lf 3154255887) (lf 3154255887)) (lf 68723570810909) (lf 2105593) (lf 8855247889082935050268)) (node (node (lf 10537361555) (lf 846770192460890148) (lf 10537361555) (lf 10537361555)) (lf 2040033) (lf 3547567) (lf 136355548954736)) (node (node (lf 10847144907794593103878) (lf 97864320385074) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13282196226605860044900) (lf 3359103) (lf 7785406476)) (node (lf 33538930286613) (lf 70926621122665) (lf 85771570872336) (lf 74768132964360)))) (node (node (node (node (lf 1138823) (lf 74774575611912) (lf 1138823) (lf 1138823)) (lf 1107986675685277862) (lf 16846250171) (lf 9297969740255699828752)) (node (node (lf 29139004465171) (lf 7785512972) (lf 29139004465171) (lf 29139004465171)) (lf 614467) (lf 3490065) (lf 16912449580)) (node (node (lf 270363) (lf 101162317971492) (lf 270363) (lf 270363)) (lf 778319) (lf 3391835) (lf 1080962874132201524)) (node (node (lf 33538124849165) (lf 7785513042) (lf 33538124849165) (lf 33538124849165)) (lf 7449731119) (lf 10940022812) (lf 7785406500))) (node (node (node (lf 13355786375) (lf 93461307097100) (lf 13355786375) (lf 13355786375)) (lf 16711622809) (lf 17181941948) (lf 136349643374616)) (node (node (lf 5838921751) (lf 891810587452260372) (lf 5838921751) (lf 5838921751)) (lf 12175328513094792527882) (lf 3178789) (lf 138550545711156)) (node (node (lf 999887088542466190) (lf 127551134302244) (lf 999887088542466190) (lf 999887088542466190)) (lf 1990887) (lf 3211625) (lf 1117024657037197384)) (node (lf 1433745) (lf 1974505) (lf 16107044931) (lf 122607895199800))) (node (node (node (lf 5033271307) (lf 7784923148) (lf 5033271307) (lf 5033271307)) (lf 1126003273486450842) (lf 2023647) (lf 100066027552796)) (node (node (lf 10268893321) (lf 127550328897556) (lf 10268893321) (lf 10268893321)) (lf 12618104422856248672278) (lf 3162419) (lf 136353267253326)) (node (node (lf 303139) (lf 1044928579286925354) (lf 303139) (lf 303139)) (lf 6912794663) (lf 3252619) (lf 6375505932)) (node (lf 1482805) (lf 8121147495) (lf 1135009371618508858) (lf 6376095826))) (node (node (node (lf 7600842263877932630150) (lf 97864319909900) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16980091067) (lf 3227907) (lf 1116978477548503068)) (node (node (lf 14698111115) (lf 1044928579017981988) (lf 14698111115) (lf 14698111115)) (lf 136354475983000) (lf 3490121) (lf 98960878764076)) (node (node (lf 1035923583015338118) (lf 101162318118968) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16644964585) (lf 10939293740) (lf 122607492284436)) (node (lf 64325255864341) (lf 13872528070710259515448) (lf 100065222246416) (lf 846751500762972168)))) (node (node (node (node (lf 89070240874630) (lf 801715508247674888) (lf 89070240874630) (lf 89070240874630)) (lf 1515577) (lf 68727732084845) (lf 8264843990133075312664)) (node (node (lf 29139004465157) (lf 103358119837716) (lf 29139004465157) (lf 29139004465157)) (lf 98531217821732469624815622) (lf 3293461) (lf 123156980039726)) (node (node (lf 221199) (lf 103359596429348) (lf 221199) (lf 221199)) (lf 1827023) (lf 3375457) (lf 8855401024664405458996)) (node (lf 1433647) (lf 16040714415) (lf 360483) (lf 1004411579695415334))) (node (node (node (lf 13355901063) (lf 7247921164) (lf 13355901063) (lf 13355901063)) (lf 94905178124558541550600218) (lf 1007735) (lf 783709902878392344)) (node (node (lf 14429659287) (lf 846777889042399252) (lf 14429659287) (lf 14429659287)) (lf 16040714439) (lf 3309861) (lf 136351656640566)) (node (node (lf 2214797329) (lf 828753596404662310) (lf 2214797329) (lf 2214797329)) (lf 7315726437) (lf 3244397) (lf 9298140915524447191126)) (node (lf 32439284441139) (lf 7852679219) (lf 102265520603180) (lf 122608163635260))) (node (node (node (lf 93468824289419) (lf 91264968343564) (lf 93468824289419) (lf 93468824289419)) (lf 33539064504365) (lf 8658067553) (lf 119857237147676)) (node (node (lf 12416393353) (lf 7785512980) (lf 12416393353) (lf 12416393353)) (lf 135804116066455) (lf 3506487) (lf 138552827412566)) (node (node (lf 1368227) (lf 828760195756130354) (lf 1368227) (lf 1368227)) (lf 16040911047) (lf 3473785) (lf 122607894986764)) (node (lf 64325255864371) (lf 7986667575) (lf 1008919577168183374) (lf 14966227026))) (node (node (node (lf 1224996691971784712) (lf 1044936275599491084) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 16980091037) (lf 3318163) (lf 9298140883638609985564)) (node (node (lf 51129237020685) (lf 846774590507466788) (lf 51129237020685) (lf 51129237020685)) (lf 16779034843) (lf 3293515) (lf 123151745351724)) (node (node (lf 90068884478223274941366282) (lf 1044936275599786040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16040943787) (lf 89619861700624) (lf 14966030356)) (node (lf 64324987297813) (lf 16712130793) (lf 136349106503696) (lf 74769206771720)))) (node (node (node (node (lf 1409392645) (lf 828737105475076104) (lf 1409392645) (lf 1409392645)) (lf 66524279119897) (lf 114852675792889672658419804) (lf 98966247473176)) (node (node (lf 10182836929063844724740) (lf 7248052244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 126458200121478) (lf 3244315) (lf 102266661453876)) (node (node (lf 1319063) (lf 103361878130724) (lf 1319063) (lf 1319063)) (lf 12987084341976450695200) (lf 3490145) (lf 9298167918430513791028)) (node (lf 11745452199) (lf 70926084186217) (lf 12080930868) (lf 1044957720237375526))) (node (node (node (lf 13745036271621) (lf 97859890610188) (lf 13745036271621) (lf 13745036271621)) (lf 103916399583387) (lf 2105595) (lf 9298086838244058185752)) (node (node (lf 14429642887) (lf 101162317971476) (lf 14429642887) (lf 14429642887)) (lf 1695889) (lf 3309863) (lf 13825065032)) (node (node (lf 10805813393) (lf 6936777505910978658346) (lf 10805813393) (lf 10805813393)) (lf 7315693605) (lf 3441009) (lf 122608834625599)) (node (lf 92487031301390908245950482) (lf 68727597867061) (lf 131952334995500) (lf 6376013898))) (node (node (node (lf 9887580933094851559428) (lf 828755793682972684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 68723570860077) (lf 17249050873) (lf 138548935098396)) (node (node (lf 6107144219) (lf 846767993437601828) (lf 6107144219) (lf 6107144219)) (lf 1761433) (lf 3391803) (lf 138553095848026)) (node (node (lf 10773348923200854310916) (lf 97864320106546) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15503777959) (lf 3391869) (lf 14966030348)) (node (lf 29140480991253) (lf 16577781943) (lf 1135026963804553306) (lf 127558314983528))) (node (node (node (lf 1204243) (lf 103361341259788) (lf 1204243) (lf 1204243)) (lf 516143) (lf 3178765) (lf 12482723884)) (node (node (lf 85837127663781805736280084) (lf 97863783039012) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 53332555816989) (lf 3457359) (lf 810743595270570030)) (node (node (lf 1053944578863022218) (lf 101162855268408) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 68727060930605) (lf 981874338628845584) (lf 122606686879780)) (node (lf 12617973941) (lf 1153058410315186360) (lf 6641611572038928285712) (lf 74772964868104))))) (node (node (node (node (node (lf 155659) (lf 846751500763168776) (lf 155659) (lf 155659)) (lf 135802102669491) (lf 16980599019) (lf 7896017190651223769104)) (node (node (lf 12013723795) (lf 127550328897548) (lf 12013723795) (lf 12013723795)) (lf 2105529) (lf 3408145) (lf 15033172012)) (node (node (lf 103364831715482) (lf 101160573141028) (lf 103364831715482) (lf 103364831715482)) (lf 794719) (lf 3293523) (lf 837768491569725492)) (node (node (lf 33538124898317) (lf 1044938474891575356) (lf 33538124898317) (lf 33538124898317)) (lf 7584211023) (lf 927831143637172248) (lf 14965948452))) (node (node (node (lf 9597689991) (lf 1044909887320719368) (lf 9597689991) (lf 9597689991)) (lf 16711622839) (lf 140754468946108) (lf 117657945423896)) (node (node (lf 1677910023) (lf 93466273333268) (lf 1677910023) (lf 1677910023)) (lf 50033081278475) (lf 3440927) (lf 123157382692916)) (node (node (lf 1826971) (lf 127550328897572) (lf 1826971) (lf 1826971)) (lf 942187) (lf 3260771) (lf 1135026961187029064)) (node (lf 16040452239) (lf 1657395039200723048) (lf 14362632278) (lf 122607492825138))) (node (node (node (lf 10201669766) (lf 6174310412) (lf 10201669766) (lf 10201669766)) (lf 138001260109979) (lf 2056431) (lf 10469343260)) (node (node (lf 10330320810210796666888) (lf 103361878130708) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12470512453668972421186) (lf 3359023) (lf 16912449608)) (node (node (lf 1319057) (lf 891806191956049962) (lf 1319057) (lf 1319057)) (lf 7047274567) (lf 3178869) (lf 122604673974280)) (node (lf 8929043885775664726162) (lf 13724936103172250566708) (lf 1008906383028650038) (lf 14966161482))) (node (node (node (lf 5301739535) (lf 93466273333260) (lf 5301739535) (lf 5301739535)) (lf 68723570745373) (lf 2105585) (lf 9297969746852769595420)) (node (node (lf 12550643867) (lf 891806189405683748) (lf 12550643867) (lf 12550643867)) (lf 1843353) (lf 3293511) (lf 138554572243056)) (node (node (lf 10847144912192639614982) (lf 846777892263657528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 13282160193960349040712) (lf 3383707) (lf 14966226956)) (node (lf 64325524332597) (lf 66528306077753) (lf 6641530507245635469328) (lf 74769206706184)))) (node (node (node (node (lf 1204359) (lf 6789167505832317108232) (lf 1204359) (lf 1204359)) (lf 1107986675685277846) (lf 16846119099) (lf 85772107743256)) (node (node (lf 15944596496389) (lf 93461307228180) (lf 15944596496389) (lf 15944596496389)) (lf 680003) (lf 3522833) (lf 98967723868206)) (node (node (lf 270359) (lf 101162854842404) (lf 270359) (lf 270359)) (lf 1843423) (lf 3244381) (lf 8043708256622689763380)) (node (node (lf 59927477723173) (lf 7785513052) (lf 59927477723173) (lf 59927477723173)) (lf 16175194347) (lf 85766739091484) (lf 14966226980))) (node (node (node (lf 11208351879) (lf 101158828015628) (lf 11208351879) (lf 11208351879)) (lf 1116994424628740248) (lf 1056891) (lf 138548666662936)) (node (node (lf 10268893331) (lf 1044932977064558612) (lf 10268893331) (lf 10268893331)) (lf 12175328519691862294538) (lf 3195173) (lf 12214403126)) (node (node (lf 2214830105) (lf 7785512996) (lf 2214830105) (lf 2214830105)) (lf 1892515) (lf 3260777) (lf 1135043453861691464)) (node (lf 1974447) (lf 2105585) (lf 16644333688) (lf 122607895412792))) (node (node (node (lf 5033385995) (lf 765703198936973324) (lf 5033385995) (lf 5033385995)) (lf 1126003273486385306) (lf 1153058960071049438) (lf 10469572636)) (node (node (lf 12416393367) (lf 7785381908) (lf 12416393367) (lf 12416393367)) (lf 12618104422856248573974) (lf 3277107) (lf 138552290541646)) (node (node (lf 319523) (lf 93466273873962) (lf 319523) (lf 319523)) (lf 16040927463) (lf 3375481) (lf 14965440524)) (node (lf 33538930286643) (lf 8121147479) (lf 113260637044808) (lf 127558314950738))) (node (node (node (lf 1187857) (lf 846777889042399244) (lf 1187857) (lf 1187857)) (lf 139100906021021) (lf 3260675) (lf 1134992876326420508)) (node (node (lf 14698373275) (lf 93465736462372) (lf 14698373275) (lf 14698373275)) (lf 1794139) (lf 3162443) (lf 927840484519739436)) (node (node (lf 1035927981061849222) (lf 101162854989880) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7315742795) (lf 123156241842243) (lf 122608834625556)) (node (lf 33538661720085) (lf 13872496543863466164280) (lf 9664266256) (lf 74772964802568)))) (node (node (node (node (lf 872488965) (lf 828737103193374728) (lf 872488965) (lf 872488965)) (lf 31339772813337) (lf 68727329366109) (lf 9297861658262689251352)) (node (node (lf 83417800140907063963435012) (lf 108856349065236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 126458200178887) (lf 3424537) (lf 131953073193006)) (node (node (lf 188431) (lf 103360267517988) (lf 188431) (lf 188431)) (lf 1843297) (lf 3408225) (lf 8265123228703135580212)) (node (lf 11142112669538808283150) (lf 8855513644349823500462) (lf 1335340) (lf 122606687174694))) (node (node (node (lf 13356032135) (lf 7784792076) (lf 13356032135) (lf 13356032135)) (lf 103916399648939) (lf 1007727) (lf 810731500642664472)) (node (node (lf 12282159251) (lf 101160036270100) (lf 12282159251) (lf 12282159251)) (lf 1071978770998018190) (lf 3326245) (lf 12482838586)) (node (node (lf 6509830169) (lf 828753597075750950) (lf 6509830169) (lf 6509830169)) (lf 7852597349) (lf 3285391) (lf 9298240000213807661152)) (node (lf 32439150206995) (lf 16577880243) (lf 113260637044780) (lf 122608163913788))) (node (node (node (lf 15944059559947) (lf 1044926379994693644) (lf 15944059559947) (lf 15944059559947)) (lf 33539064504349) (lf 8658034801) (lf 123155772080156)) (node (node (lf 828750302635278472) (lf 765703198936973348) (lf 828750302635278472) (lf 828750302635278472)) (lf 1108007568553853078) (lf 3277113) (lf 123159932829786)) (node (node (lf 1400995) (lf 846774593728774194) (lf 1400995) (lf 1400995)) (lf 16040911015) (lf 3506553) (lf 6375948300)) (node (lf 33538661834789) (lf 16712130775) (lf 1117005968225271886) (lf 127558314950748))) (node (node (node (lf 1224996691971768328) (lf 101162317971468) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1135011022429913244) (lf 3326211) (lf 11677319212)) (node (node (lf 51131384569877) (lf 891810587452260388) (lf 51131384569877) (lf 51131384569877)) (lf 14899962010) (lf 3342667) (lf 131948912115756)) (node (node (lf 837765199679471754) (lf 101162318266424) (lf 837765199679471754) (lf 837765199679471754)) (lf 16846250155) (lf 810737552788455440) (lf 127558314950676)) (node (lf 103366442524850) (lf 16712130745) (lf 138548129792016) (lf 801715503818244104)))) (node (node (node (node (lf 2483134469) (lf 828737106011947016) (lf 2483134469) (lf 2483134469)) (lf 1405189058262892568) (lf 114852675792889672658419772) (lf 100065759117336)) (node (node (lf 10182836931262867980292) (lf 7784923156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1035945575865442438) (lf 3391773) (lf 12080185396)) (node (node (lf 1319055) (lf 108858899480612) (lf 1319055) (lf 1319055)) (lf 12987084341976450695200) (lf 3514795) (lf 9298239976024551850036)) (node (lf 11745452175) (lf 13577380161132323242088) (lf 12215148598) (lf 122606687453222))) (node (node (node (lf 40133852274697) (lf 101158828146700) (lf 40133852274697) (lf 40133852274697)) (lf 138001394393259) (lf 2105591) (lf 9298122867041077215256)) (node (node (lf 14429905047) (lf 101162854842388) (lf 14429905047) (lf 14429905047)) (lf 1974497) (lf 3326247) (lf 14630469704)) (node (node (lf 1319069) (lf 801734198334734378) (lf 1319069) (lf 1319069)) (lf 7852564517) (lf 3457393) (lf 122604673400840)) (node (lf 92487031319405306755432466) (lf 66528306044981) (lf 138549404860460) (lf 6376095818))) (node (node (node (lf 9887652990688889487364) (lf 846770192460890124) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 68723570860061) (lf 17249050865) (lf 810733699665920028)) (node (node (lf 3959644171) (lf 91266713174052) (lf 3959644171) (lf 3959644171)) (lf 16711950551) (lf 3506491) (lf 131956428636256)) (node (node (lf 10773348927598900822020) (lf 97864320254002) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1908841) (lf 3416479) (lf 127558314950668)) (node (lf 64324987412517) (lf 16577650871) (lf 1117015863829921888) (lf 127558315049064))) (node (node (node (lf 1543675923) (lf 103361878130700) (lf 1543675923) (lf 1543675923)) (lf 1548473) (lf 3244301) (lf 589868)) (node (node (lf 85837127663781805736280076) (lf 97864319909924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68725718605853) (lf 3490127) (lf 8855247898978539700270)) (node (node (lf 8633913991695749628042) (lf 1044938474622894140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 68726792429613) (lf 1008895936393117712) (lf 122607492284452)) (node (lf 93696104730989123407855638) (lf 8389615707) (lf 6715425569931664982032) (lf 74774575480840))))) (node (node (node (node (node (lf 286739) (lf 1044909887320260616) (lf 286739) (lf 286739)) (lf 135801968418983) (lf 16980599003) (lf 8043591143241168617488)) (node (node (lf 12013756563) (lf 7785381900) (lf 12013756563) (lf 12013756563)) (lf 140750106329248) (lf 3440913) (lf 16107044908)) (node (node (lf 12617752730) (lf 101161244229668) (lf 12617752730) (lf 12617752730)) (lf 778331) (lf 3359063) (lf 8855274923874838855732)) (node (node (lf 59927477723179) (lf 103361878523964) (lf 59927477723179) (lf 59927477723179)) (lf 7584210991) (lf 1008895936929988632) (lf 14966030372))) (node (node (node (lf 10134560903) (lf 1044909887589253128) (lf 10134560903) (lf 10134560903)) (lf 12416622745) (lf 140754468946108) (lf 123155503644696)) (node (node (lf 3691192343) (lf 828760191729549332) (lf 3691192343) (lf 3691192343)) (lf 12175328519692063694914) (lf 3490079) (lf 131953475846196)) (node (node (lf 1237135) (lf 7248511012) (lf 1237135) (lf 1237135)) (lf 106994141370981130044981282) (lf 3309923) (lf 1117015860944044104)) (node (lf 131403384971407) (lf 1657395039200706664) (lf 16107044899) (lf 1004411580903374904))) (node (node (node (lf 10201727113) (lf 127550328438796) (lf 10201727113) (lf 10201727113)) (lf 846779546229620890) (lf 2056415) (lf 95667980976156)) (node (node (lf 10330428900450345598996) (lf 108859436351508) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12470512451469747699730) (lf 3408175) (lf 123159127523406)) (node (node (lf 1843361) (lf 93465736790058) (lf 1843361) (lf 1843361)) (lf 7047274535) (lf 3277173) (lf 122604674187272)) (node (lf 8929061900174174208146) (lf 2023543) (lf 981886984287633466) (lf 7785406538))) (node (node (node (lf 5301985295) (lf 97862709297164) (lf 5301985295) (lf 5301985295)) (lf 12685107381) (lf 2105569) (lf 981870486714122268)) (node (node (lf 14698127515) (lf 93463991631908) (lf 14698127515) (lf 14698127515)) (lf 2039961) (lf 3424585) (lf 138555109113976)) (node (node (lf 819750800901554310) (lf 846777892800528440) (lf 819750800901554310) (lf 819750800901554310)) (lf 16108036326) (lf 3441023) (lf 14965571604)) (node (lf 31339638464533) (lf 13872528070710259515496) (lf 9664036880) (lf 765686706262343688)))) (node (node (node (node (lf 1335431) (lf 765686710691774472) (lf 1335431) (lf 1335431)) (lf 1107986675685179542) (lf 9298289549712696230074) (lf 702645109585575960)) (node (node (lf 29139004497941) (lf 97859890610196) (lf 29139004497941) (lf 29139004497941)) (lf 1630279) (lf 3178773) (lf 11677532206)) (node (node (lf 270351) (lf 891816085010481188) (lf 270351) (lf 270351)) (lf 1827035) (lf 3277149) (lf 8855364995867386429492)) (node (node (lf 59926403915789) (lf 127551134335080) (lf 59926403915789) (lf 59926403915789)) (lf 16175194319) (lf 981874339434151964) (lf 1004403883113906214))) (node (node (node (lf 13355835527) (lf 103358119706636) (lf 13355835527) (lf 13355835527)) (lf 94905178124558541550665770) (lf 1056887) (lf 83567715909656)) (node (node (lf 10268893319) (lf 97863783038996) (lf 10268893319) (lf 10268893319)) (lf 12322920488879339945998) (lf 3227941) (lf 123157516910646)) (node (node (lf 2214830097) (lf 765703203366191142) (lf 2214830097) (lf 2214830097)) (lf 1990891) (lf 3309929) (lf 9298140911126400680014)) (node (lf 16107552912) (lf 1990771) (lf 16912769148) (lf 122607895478328))) (node (node (node (lf 11476787339) (lf 828753594659684364) (lf 11476787339) (lf 11476787339)) (lf 1126002723126591642) (lf 8658067577) (lf 113260167282716)) (node (node (lf 10805780617) (lf 127550597431316) (lf 10805780617) (lf 10805780617)) (lf 16577650887) (lf 3359031) (lf 123159664394326)) (node (node (lf 352291) (lf 6936804531906789441586) (lf 352291) (lf 352291)) (lf 15638257863) (lf 3424633) (lf 14965571596)) (node (lf 31339638579237) (lf 8121147447) (lf 131952334995528) (lf 7248535634))) (node (node (node (lf 1224988445433233416) (lf 101160573141004) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12685058205) (lf 3285391) (lf 8043744272225569259548)) (node (node (lf 1286173) (lf 93466273333284) (lf 1286173) (lf 1286173)) (lf 51133398278219) (lf 3244363) (lf 963869282075574316)) (node (node (lf 1400875) (lf 101161244442680) (lf 1400875) (lf 1400875)) (lf 7315742763) (lf 734172510832263184) (lf 14965882900)) (node (lf 64325524299813) (lf 13872528070710259417144) (lf 123154966773776) (lf 1044909887320064008)))) (node (node (node (node (lf 1409359877) (lf 828737104401334280) (lf 1409359877) (lf 1409359877)) (lf 66524279136309) (lf 68727329366077) (lf 10200907800)) (node (node (lf 10182728842672787832836) (lf 4966350868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 117661570228358) (lf 3490073) (lf 136351119769646)) (node (node (lf 86441664369572614215221262) (lf 1044938474622779428) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1585337444088922204) (lf 3440993) (lf 8855419039062914973748)) (node (lf 11142328850567594852366) (lf 1974385) (lf 548908) (lf 122606687240230))) (node (node (node (lf 1122313) (lf 91262015537164) (lf 1122313) (lf 1122313)) (lf 103916399648923) (lf 974959) (lf 1116976278525247512)) (node (node (lf 14429642899) (lf 101161244229652) (lf 14429642899) (lf 14429642899)) (lf 1843407) (lf 3162407) (lf 131953878499386)) (node (node (lf 6509830161) (lf 846767996659007526) (lf 6509830161) (lf 6509830161)) (lf 7047258149) (lf 3375473) (lf 9298276037806919712880)) (node (lf 63225878454323) (lf 16846315699) (lf 119857706909740) (lf 122608834723910))) (node (node (node (lf 15944059559941) (lf 91266713174028) (lf 15944059559941) (lf 15944059559941)) (lf 68723570860085) (lf 8658034785) (lf 131951865233436)) (node (node (lf 1269787) (lf 801731996492808228) (lf 1269787) (lf 1269787)) (lf 1843415) (lf 3309881) (lf 131956025983066)) (node (node (lf 1466531) (lf 846774594265645106) (lf 1466531) (lf 1466531)) (lf 16577781959) (lf 3539321) (lf 6376013836)) (node (lf 33538661834773) (lf 16712130743) (lf 1008923975214694486) (lf 14966161500))) (node (node (node (lf 1187983) (lf 101162854842380) (lf 1187983) (lf 1187983)) (lf 516155) (lf 3350935) (lf 12080021548)) (node (node (lf 51131384569869) (lf 97861501337636) (lf 51131384569869) (lf 51131384569869)) (lf 137453853434010) (lf 3359055) (lf 136347495497772)) (node (node (lf 1053944579064422562) (lf 101162855137336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 137454927306922) (lf 837759150552727568) (lf 14966161428)) (node (lf 12349513906) (lf 17249018089) (lf 79169669398544) (lf 828737101985120264)))) (node (node (node (node (lf 2483200005) (lf 846751502910849032) (lf 2483200005) (lf 2483200005)) (lf 12416639157) (lf 114852675792889672658288700) (lf 102264782405656)) (node (node (lf 10182836931263069331460) (lf 828753594659684372) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 57729259986953) (lf 3473693) (lf 113261777895476)) (node (node (lf 1826977) (lf 108859436351524) (lf 1826977) (lf 1826977)) (lf 1585337444088922144) (lf 3539297) (lf 1116994970222919738)) (node (lf 16040452267) (lf 13577380161132323242088) (lf 12483584058) (lf 122606687518758))) (node (node (node (lf 9740205143286557491204) (lf 103358119837708) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 138001394393243) (lf 2105583) (lf 8265123213309972791320)) (node (node (lf 7896026202252887867526) (lf 103359059558420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1843345) (lf 3162411) (lf 15033172040)) (node (node (lf 15100813469) (lf 801734199945347114) (lf 15100813469) (lf 15100813469)) (lf 1892455) (lf 3482023) (lf 1004393985495842824)) (node (lf 102816619602099) (lf 68727329300533) (lf 927840490224205876) (lf 14966030410))) (node (node (node (lf 9887652997285959254020) (lf 891806189405683724) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 33538661785629) (lf 2105597) (lf 8043591149838238384156)) (node (node (lf 6107389979) (lf 801734195516096548) (lf 6107389979) (lf 6107389979)) (lf 15101255833) (lf 3522875) (lf 136354475212896)) (node (node (lf 88255274414894044026257412) (lf 1044932977333436466) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 66528037642341) (lf 3441021) (lf 7248535564)) (node (lf 64324987412501) (lf 9150697582724241866934) (lf 1135030262339436640) (lf 7785513055))) (node (node (node (lf 1812111379) (lf 108857825738764) (lf 1812111379) (lf 1812111379)) (lf 1548449) (lf 3260685) (lf 13825065004)) (node (node (lf 103364831715482) (lf 846777889042399268) (lf 103364831715482) (lf 103364831715482)) (lf 68725987057693) (lf 3162451) (lf 1116988373153153070)) (node (node (lf 33538124898341) (lf 103361878245436) (lf 33538124898341) (lf 33538124898341)) (lf 13429788193594314408036) (lf 1080953530431176720) (lf 122607894986788)) (node (lf 93696104730989123407757334) (lf 8389615675) (lf 6862999522521609830416) (lf 765686706262540296))))))
set_option maxRecDepth 524288 in
private def p14061 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbda27cc9ef09f126561bd8994863b0bfc18e447188e2130a502c21513d527962ac831a8a1727940ba41bb8a161452052c06500e1028e05280a30376133423649f581b209744fa4a03814e0322082c0e70209038e071810294030e2c15749ff876a1132256c38b032d11a623484ac93fb102c18f438984ba0e224fdc06300e127e622481a893ef114c18d49f587fe08ca4f9c4e90a3127c60b88232887310e44f7c509059927b601e8072934326841d149eb826e00f44f4c31f13aa03224d4c0591351279e01e80751367122418f49a980c605c403889b30a9713142414531824e0352265c067056112fe1bd854a894f0bfc1e8c13100b2267c4d48519022602d4038438987fe036413b82ff08a604c418285130a2a136428d8525046608c407d80fd0842107c29a804906de0ecc04083810a6212fc26584a702e606ec1e883890a41279607682f693c7037c200823293c302c410749df805205aa4eec0d3008d276e07382f693b30d6c14d49a393460e0a4d4c131135126c609c8100932b11444d8899e88630ffc294838702e214dc26284d9132a065a1d3c0ed081a0bda1d0c3a708620e824d8c5150a3214942938421086a0e8a4d4c99f135203f24d5c0b500e5269e1c28291056126862b2831e932b044c1194027804e010a2b3c31b0acb102c2a0456380f2011a0ccc38b0331157603a849f816a127a2adc31b084215662928514804f0094013812a8aa311c4251454b80e20e8c2a3c48d0a8514fe03280728a7b114c17f831a89bf137c28f4535883e0ce4210452988a226c228ec339134114460c789aa89fb007c4ca44e38296269a0cbc27b032d05ce0a7817283ff09e40ff4165829a05920b1c14d02c5066613d8198832b09ec0ca42ab85160aaa117c277045d05760a5815c82b3052c0ac415f8296057a0dec15103790b1e14682c6858b0a3416242f1860e0bc2157c30b055d1276271849c89bf138c26f449989c61262246c4e30919045e28e811689d7147427e448b8a3a122a270c51d09d5125e28e84968013138400444b589c212d2238c51108e1120628884808a0b144428245278a7e14f227dc53f09f513a629f84e88a13154428444e78aa2139a292c55d0ab5142e2ae850a89b7157426d45218aca148223ac56508e9141e2b2850689ef159427b44d98aca1362267c565099d148e29a85468a1f14d428744d58a6a1352070c54b01c114362a5850c89df152c277447d8a9611f2253c559094d13fe2ac84fe8873159c21c45218ac610e2193c525064d12a62918326894f148419344a58a520c9a251c527064d045e2538116893b12a408b449b894a045a23ac4a3022d038624d80e0801311d4004447188e20022236c46d001111ae2358008863b04c4182831d0a2a157424e80d901f6156c1ff841f0a26159426c81df046309dc118423384ee08ca165c30905950b3618482cc85630c2c15842a985160aa2156c28b05590a9e14582a685930a34164431b860a0c6a18bc305062d0c6618283189387089c4e1499f826e26ba1c6c33b133d0a4e13b838c85130a2414942b586260ad20bac15502e905e60aa817882ef05540bb42f3861e0bca0b6c15302d905a60a9816882f705540bd41c182ae07020e2c1570389059e0a9816685ab0c4416a41c982ae07220e1c1570385071e0ab81c682fb05540be42f5861e0bd217bc30f05ed275e06389d58a2e12562a8849489271444249809a89a3154426849d3937215221acc35906a20fea4e8c03506b60a724e7c0b10419207e06c80fa894304c428f80fb09c612823fdc14101a91fe62048248863f0c1418f436986a20da23f1c0b10411153e28b80f78aa2153a07ac7f90ff603d407b87e28ff71fec07887ec8ff31fe43f580f3103d273621e84430845272e08c812101a9272608f812901a9271e29781390242040a4e2c35906aa11320ddc151037514be09c80d488f3117c143403f807e14bc28884789387050c13882869383102412649bf81ca04124dec44f0776107a4ddc451083d26e62888492936f0ca4195840e839f0d6c0e749b588ce051c14349b3870e09ec031819693630e1c1bd83a2935f0c1422c831c935b0ce420b838293570cec1b7814f0092267c0b984bf0955132e2ac84ca83fb09e40fe44c58aca13124d4c5150a37157424e416b82a605aa0e7c153039d102e28e851a871b100406f82308213102c1c6844c820f041c08c8108934f0cdc0ae42938696008c14949a588ba108a4d1c533095d268620a83c2933f052c00e818f02bd14ce2a58532933b0e5c0d7499b87ba02f4106499980f2010a276c4ed0ab212aa4cbc0830139265619e81f302bd264e14683b101060b224a9c09d0a5712c4248c53509210fde1f983f7089912f61b6838288570c4c1c982b4885310a421d842a844302c411080d488ef11dc25e44e58a221392281c55909d912fe2ac84be88df11bc281446988d214aa266c46f099913ce1d5836688e711cc27944b78ab212da244c519016b14fc2444013817202d400940af815e02b4009494f80c601ca0e7c03502d9056e0a5815a839b07344a789931236073c4ab41cd92a607940e681e111f9264e0e981e911e5253e4a7895392a607640f788f092a724340ea8952929f23fc4a781dd12cd26464c88993002a0064414499393221fcc00e87e29323005c00d801f0fc9) (q (ReplayFast.packedGroup 6 0x1286250831a8feb08941fd479988ae1b8a3cac7950f32295c49540918fea024252cc41d08660faa52bc1df03e623e252ac26b04e2071a27cc4f90561292e0548a4a94a3029c45641ff88ae07fa525c291079a0b320ffc13503fd280622c831e923f116418b47998f2a2262157c799055d134e08a82b083ff134c0ff48f5879e08641f744138826148244ac0bd041d138627085409027021c52547fd87f20daa3fac7f50ffa076c40944ed89da0ab2405c23503ed155608880fa892f1344456431d88a60c72235c1df11190abe48f889503be23d208bc4570c85038601a816a81231fd4405404d8776113c032830b02660fac2aa854d092e13ac08b8a010a42031c06482af00fe01341fe808f012200e4070846a949b03b40738274949708dc0e34a05814e2812524c44f07760faa522c457147704d418f48d7843619da272c1df11ad0a2625d84e505110ace1598035053128d633f8a350cf927ce4f9831e946b0a443404a3185220b32516c2e30585190e321831e94530f3c1f74a1b8a9e0c7a1cec527073901060058040942b0274002805e9407002c0bc49e7803a29320dbc309036d276609989e693a30cd452449c985f2286a4e1c01f146925860998a028863096c218431d84ae0c723c8c1310f211d4617d875092b3007452244a5803e129227ec14b09f9254e13d8a3a91a3050c50a44a784ca129a0b9c18902e5231e12e8a288f37117c4e1434386861e6a0b9c04906de05ca456c3cf03f922ae18d84fb05611f560f381eb10151f3601982968f3f048408d81008f3b00bc0954163868e058a3ccc79903ba076c4634799915607cc4ac47958f2a25840f988ac8f2b07740ed88d08f2727fc0e3479185f60c6a3c7c37b08a20e8a3bec43f088a108a3bac13d050d1d4606d87508ed304c407d4751826203f23a0c457142d18fe00f81f30c7d199e186830f0e46199c17f87248e7f07cc0ef877c8e77020c5254739810628ca30ac01f12a60572252c1e702b910e611a827486bb0bbc528880e86871e5c00b879f0f320cd41d887510f2a1e74003c36d000d0d061a0831106261f321a0c35d0e9a0d0c25284390e7e006419b815d0962148c18683111462030417583e10eea0d041e044a583da079c3c7827d06220c4c3c8443980f218543c983e38052010a1a2c01f09490d0e04189c886830ec44e44323803e276200bc35d0e9a0d141a38775002e07cc3ea4017868a0d1c19f835d0ed21d043c983210e7e005c3a6432181a61f0200bc345068e1dd439c834306820c841918303002e1f540ae84ab096612c427f89b90a46272404182c701360b241e083c301520f8c1fe84388e730c44189873b13a21ce24e9ca2d02b91ec600f809a8f231ec44e8879093930c44189879713a21eda3b4c44108960d741fd8769061a0c444e482ea8ed31104186831108960d743b489b387f60baa3b4c3450c2a1edc3b489b301060c84060809b092212c40ae87d49367007c3ea474186220c4c14a473f86220c4c3a089d10e7d1e3e18883130f4e27443c747d586220c4c3ea474d8ee61d323eec3b107811f6e1a3802102c51f561a383450f9b1dec4e887808ee71dcc3e6876e8ed30c441898347068a1da44e8876c8f9b1de432083350ee20ec43ea876d068a1f323eac31106260a5419f87cd800e0db43bb447380ca1572003c2ef0516203c278847308de128c00382c88f8300a4022477586220c4c3cf89d10f711d7622c89a08c7f0ec431f89968c87153c1f746418fba1f341d887c10c821f543ba84f105de020c4d946418f9a1f043ed836d0faa203c3ae461586220c4c30a463f93a60f0a308c6110c8618fc17f86408c870bec17e8642895b019c256466f86220c3c17c82ff0cdd294e2b283a49487020c3ac49d983e6057230ac02b052d184e01a89d88c23184430a8612901f012c52144fd831e13f2400c181101d1fd63fa81dd03be1fca3fac7f503e62002528c325059112960c584a488ff124423f4a4f865e05ea526c95307190bce20382f282db0cac0b644a583da03c44a9815e81a30344066812a8557012c1b682aa88ef11dc25242d587ba0b52525c2ef059129261f283c0948f003451b4a45831e056a521c2ef05590e061b6838082fb0cbc0be4a4185d60ec41f083c0947f07a40ae4381872e0e0251ec081013527f61f286a888d311a41b144d393fa134a51dc30b00ce045a51ac08103b628d251cc04b0966120402f4a3780f2010223ec05d08fa12ba51ac09b0a56138a519c01f1463026c295815c945f0f04516c523096128ae0148166940309dc1ff852093ff0edc4ff442187fe10824f2c0671401156608980728837279420d453d85f20ff422981310a7a098c2ac4a2981b2289e1ff8230944b114c17c831a814b04dc0524a23826e0c7a25ac4b5094928860d881f8943f0e141d141ff8432029c1e781fe943b0d8437342d5817a0b5230ac2f90c29286e1fe855a943304d40644a17879a0faa4f4c457026a27a2390c3ff07fa1c8250ac22701a9284e072812a940700f45014a1189b208ca507c53d08db122403841b781560f4c08b84d303f906d60db81b508da26ce23782c88abb04dc4d9807281f3157407c4a0d807a0322505c37502f52826098853c89f713ec28c4a0784120f640e349ef83660a4a2acc559083d156e229855a85ef04844d840eb81d6) (ReplayFast.packedGroup 6 0x258408182110b390b762b88599057a168428385950b1604bc02c85a90b460e1403280710906122c27b8541134e247c2d282dd0b5915360aa87e68423055c0a981550242048c108450780d20e4c2a6442188a20dec20e440d88a21082076c0ed0819092e221843d04ce219c12542b1852213dc28382b1086e28c2391c4d11442138a334c7290cd20bf4391426d84da040a206c15702aa1034127480d8456202a400c80d10351f9e3f38800888b11142124a4d87ae083a4a4c2690ee90c5e0a1845f04d60a1a12ac457062d03ee12a82fb01f5229613981069143223445081dd1149091e1348246927b24f40ee8948945309f43ff4a1782e2137a27dc38b09f526de2328a0c903f097440f48878426202a411c125089912d61eb820a848f0394123449b893627d204ac0830129057e16083668297052c19d836d096a057a236c34b14510a7609b846d0635075614e81d49023208c40881dd1009127e24f875088430dec210486782320a1a405c13d04e611e21c4c867110d0c76504831d0711126e28c80b5014910ae12e842086b302942a584ac834701a421540b9844a0f5c106820b025202e40d1844c85270f5c1058359093503ee06c813108ae1e4428b85130a2a03dc26c851b052603ec0e881df142d076640581fa83af075c0f781d483af075c44e81d9111d075e0eb81f111f908fe526823f136d295e11187e2854711641b082a2894304c417d84a08ab70bfc098855a9493116c1fd4a19814e086450c4a038dc6086c35349d3908e03cc44c49a9826e297a4abc67d0bce00f430b48b187ba295a454c1430a5504361b0810c85e30eac1b542d39372000214ec1dd03de07cc45441d583aa076c0f6895683ab23140ea88b081fb036412e80fc821f27fc0e4407585a60a72037c06f021e01d2086c459021906ee18d81bb05e11f5e0b087d68f0f05d40bb80110f0d252e0b481670652280a12bc261132908c612b823090c705d40278a668faf087c14647bf825e26a23c3c329065e071c24d417f909205fc431475b832220f22a6c155129513e61eb820c87070e2c27c436f86de0e0a011c14d0045017602e878687030c441898a7c80bb1efc02e833b0fad01763ad801d0a9a056c25984af090214cc025830d0626017403682c307021f5a2a6c75b031e1f5a267c33d13a629b2164c3b10591023e3148657011e1a9a118c21703660f3c1ff82310a9a2922118c4cf09b208c21cfc41d086a0e7a53ec34f052927462828548892f07ac4e84309832606ba162c3b1060e0c241624301860e0c1420a8300854f0c2c183836d054d0ab61b682ac80fb01fc03e8081092d29ee1eb844c853300d414c4a7987aa0fea433c84503ba219a53bc5e9007a186a14cc35b0531282e11e8a0a94eb27fc0e14a738e4a0a443974a71825e099402c80fc8333019c0cc4a53923e10dc1f74a5188c608a4506c26f0ee927e60998a0c93eb116451148df88aa288c28b851901ee149c1f38437074920ee41481df107511ae23588de89a70a5426989db86ae11324acc3610d4d252e0a981a8842327e4108491f88aa247a166c38508aa0d841d2853b0a821424166452b8162035204ac01f02ba14ac04a42cd89d60b322aac32d0aa9027e13782270ee9026622a89f48003027c00080988cab1b8417e86548c7f0cf431f44e384322942265c38b0995006600c84e291c30cec4ac4895880e276a146c3dd112903861ad80e0836b0a340da40a3814e028a43dca53140121760c788e0818b04d406247ff90f6061e0c387fe907324a44a58888830f06440c3818d10711ffe3ff883f030621723ffc18f0ffd0d5601483548acf03cc04e800500b50e8e22c8567074525060c5886291c7242c43a818112811ffe0c4819111c51f9e3f38189031e1ffa306c131026a18322a8c14504e211e2011c0230aa1263e19b898e86ab0d540b541a386aa068c0b54a6f87660f0a536c3b107851f9e3f381830fc9252e0c0894a90031fc440088089347063c4d14a6b86760572406c80d0306200a529c45914a529a64bc818f1211268622c81351341250e43c818f122d21ee43d89430302246250dc171095927d6500836114a5247e1b083a4915b247c2b2c5650741137e50484df13e91d0622b8a1b0e8102be090812700a602ba118c8ad022208c21e6c0e71361013610d83cd01520132514c02302c927ce0df8a29049522ae22988aa854727cc15148fb9136077c47d48af83ba22ba269c35305290b361e6829109a60b32533c051025529962b2891e9453048410649d586e605da159c353056513ee14884fb063d0d361a6836689f713ec2654555801e0a621cac32b065e0e522a7c0d912a5126e106820b017205aa063c453011e0bfc0634497892e126a217c44f026210ba1f6c54f07d910be131842e818f04b418d85170a2a125428d8555018d10be17f83bb14ca0c6a062c9d5018902ae03280aa87e30d8434343ed87e210bc1f6464384ce19ea086c3cf145206cc321854d021a133c4564a658a2e145407b852507d610cc4de4a63809e05e24ebc135014e275a27cc067015702ac27c422f87fe08ba52cc3bb14b113e614883d309f1298611a817694bf115c18f4a5d8022003403549d793ae0c6252dc1bf1335295e05e82108ed3023c1318a0905fe145c28a84950a360314088876881231e54157829f0121))) (q (ReplayFast.packedGroup 6 0x20c1868313076207cc31f851d01de151403f84ff05920b1c17d81b6845f110422384230702000c188830f06260bbc39787250e660a443d387b90eda07ac1d8873b13a214720b1c1110fc21ddc3c4863f01e61d82088c163082a04443c441638f1a04460b180030222030411787af0ef2079c39c422f882a1ddc04181f31465057e28184ff06b90446092811f0202000c094844b008e291c3e0820f02be04440fb81fb04ce0722088c30d061e04440e2822e82bf0cac0af411182220bfc17c865e85bb060c1b740178e9210543a3400786a20d9a001c0030642000c0b082dd0c820d04003829f088e110408f81250202108c03f4007802e1d243a2833507621cf43a380070e850b761d587fc854b0be4329407f861a0c3c334866705f60be43364003854a01fc00183810ed90016156800505910b2e19e81dd14dd0a9603f81bb8eee1104223842306220c3c1898779082a06ec539873283771dc4177876e836f0a44398407f80fe1dec3c1878d048e05343c481bb036d091e1d8878483770c44189833f06960a543c041b7851606dc3c683390946141439d8784836f0db43c1407f80fe058e19d833d0fc101fe0018163061a0c443e983f905d6020c0608a3303da01fa0b1c003061a0c440f9816301060ec41fc82eb01821ec424789b909fe152439d851d0f89058e00181f3003e057425884af0a4614cc0b18165882a1f420b1c3c3078a0c941f087d106fe0e5c1b5400380060d0a0acc1ef031a056425884af0a4614cc1e183251359000e32081bb023e0494001874f0ee603cc080878d088e1104187824708461e2420a86728007000c3b287730fa6020c1a2807f84fa1ed2001c21300061d3403ec1f3003e290c0ae8a3309620304291830d062229043ac40038c82005c1868311023e0494181877301e600740f981010c2a0574001808100fe12ac25984b1096e26e4240852302c60594000855504f6018c09981b700fa19c433783c485130d8432c424b80ca0e1425f42478f060bbc3c242318fa607cc3c2422f845e1de43b381dd0ed508be39f87a503b61e320ddc335066e1e320cbc45313d5065610f824b13e6083421d848a82ab118c24584f882a723ec0f988ae82a320cc0f988488293222c0c0894c827f08a42a841118cc20bf438a410d832e10d44f840ed80b2283a06ec1f3114d022e0c4892c801f091c15c800e80e3085c086404d88b20e92007c2dd001d008e05380a90511003e0458071009a003c0aa813f004616e42e4859100b203b4135812f13f617642ef848501b612d4049c51b14e1008e026808b00e2162c09b813f0046024c02c89fb016a146450480dd0b960bcc2e340dd82aa03b413585da812716cc07685b6804704dc182813f00c60554128827b01b60bec04985b30b6a15ac1358267071616f42d88a0908a627241fe88ab0a7a144c0dd84a106da14841df8022812704dc0aa8251027e016424f89fa811701c4026800f02aa094409f827b0ade15e42b4857d0aee04c41858067071603b42bd80db05f615cc13582670b0215d4504845313920ff4455853d0a2606ec250837d06f21484011c3b909ca0a94049808b0692008a038c071009a003c0aa8251027e15bc2bc857d0ae604c406c8171095a1324263840b09b627c4216831e80e30134007813f00e2174c2dc859102e204bc02c84ad0a9627ea038c04d0b46165409f817106b201642c5404d82aa09cc2d7815504de09a4007813f04a209ec0ab814902a615fc03885d30ada16e42e485c1071605c425684c709b608bc0d985c5116211e424385d70b0e01342ee407182aa09bc134859f08a604dc09f806302aa09441ff85070b6a16fc0b885cd0462174418f85170a26146428484c509b202d40cb8195046608bc0388073086e044406f80dd002a00840a882ca8463114c0ab81531162170c1188a050baa0b842c24507827e1624264850709591626229854c8aff0554128813f0af215f42b9857708a60ffc0b884ad0992131c20584db13e2042c18f454d8816288a007c00f05ca0af42c4857f0b7628dc2e7803d0a991ca6019879c84db03941364723927623cc0c189548b5b246c0ef88f28377036c09881ba8b530b5414c828c8b4b112421f83fa85130a24236435386a6276a2d0c261137913ce41d884a89cb055c0a981f309c90cb619684f28b3b060c0c7884c8b3720dc0c488d48b3324bc0c08856849f110c127440d84b610320ebc25103ad02e623180b88b1f101c2114583866e28fa03ac35700e915c611188a88acf0cdc25245558036159a0dac44f14b105460a881b484c704c43b440a382a2028a063c263018d06de13c81b68a0f05c42ca4309948a1c8c28b415582aa1652123c309027d0556123813f02e20552123c5070b2905560ab8155048e1fe42cf450782aa061c2838155128223b2283c1550ffd12d628382ff0969141e2c782f90b2112d617e85d8890f055c0a984868917046c1434105827a0412243c225096911e60ab815314ad091e2ca85af02aa1ffc0ab81550b2a099412d859f048e162a16ec13f03262672108c14308f104fe2cc81ab0b32141c09f81ad058504fe15f82dd0b32168415e832d06ce0b940078a370ae204fc2838555090e084c10885a2890f119c0ab8a0d0122166a108c155042209f42ca8583007a2002108c583026600f429f8487092a) (q (ReplayFast.packedGroup 6 0x7c444841e183ce07840f488c48917021c0e0402f809e00bc03543eb8dce1b7c17f8658840b115c1f5420384060814122c245104601ea0f7c1ef08a6116439b4445887e1112243c087021d12161c383850d21091603d8245038d120650e86e4849b039c17a40e981d2070c1ca816281d309340748123072a07121dfc451077d073e0d481cf034500fe48a889301e620fa00bc3750486005c087402180420d1c01f447f8be617ac10b85e881db04dc076446b88d619f223ec45707cd06ee02781ba88f300340358086824f04dc4fb4013824e004a1b2c6770d56099432442a585fe0a9201fc03f06c90fe640e81f30fed0f161e283f888d717b402c864c82131b041bd86c4805b0424016429994d221ca14ac2990529071604381c4889f050c2328286889b060449e444b8d1219e410b867688930a041a0807c888f1b0c35682170d390d5e47388430312248a14ac28d052a1f341ab820e83530e4c0d4437986f21882204c6bf0d1e1ad43628a170c9906a603481a886f31ab410c86c28017066c1bc803102ee002c0ba43798336252a045c84b011623ba1bbc37708120de448541c9810e0722221c27108510dde20483770eb50f161e2862b042e18721e2c21b0789085610a869c88830dec1d0443b870e1d72212c0590ea10f6e1ed86c2842b188410a86ac85a30b4447f441b88ca1dd20e3c087038d102643688ff031e25921fec14508c60a1a1efc8a107be076c0f9893e83af062c4444187928626120bfc18702fd06560eb819481ff048407f434388920d0a1fcc6a90d32086430d43f7838e0e54095413b81ce04ea1efc46b11dd0f6e34e821b0c41077e44b892103be23da043c087010a01ea1ecc6a912b21a721e2c2150d650efe29f8547143d0ee634488d70c2d0ebe07b8525036905f6120817d03910d2e36886c90dba13ec34a428987b6277a124c32906cd08be1c389a082370a2432b40ff823603fa0f7c455069507b622f822e82ab08940aa4075876e0922019c03300e905ae0f681ef1179002e194800b02d50e96229841a805b00b40b542318462204c3f1438d821205a20a5c0e105a901fe194832f07be01fa029c28b0295004e0908053002509261228087039103a612680e9059209221aac39106a90e062cc88dc830b060c0c7886082ff1ffc0bf8185031623b21bfc18f0322243a1bec37502ed0de60c5887486ef06340c7886c86df1a8434c868d07061a7a1b4c847031223aa14bc175064a0562001c003052e01ea094c32314f204a21aec8e306ba062442e435d907a060c42d40b381660f7a05fc3d5017d0d662f1803d0c990d4e2f9803d0d850d4600881748697115c227873486931bf4381870f07061c4a1a2c37b13910d0e2218342847708ec0ac4041864201021a0c37506810d0e1bb832a864b002c1924341847a05da0dbc463036d059e0168166827704ec0804331921a23c40ef889086570f6c1ec833082f705ec193c32f039103160628a3a864b004405f423b847601ea188c3d707f5047618888788207048c08e81028647110c21d83fa85a3259c0f988b2852f0b4414b43218196033c03d431383d6246a188c3e510f90c3e42383e510950c3618688490666211a186c33706762222181c4b3003626e42408a1485df25bc079886e85d30cf419142e18cf219f433f8681070619d216ec33b067a234a169c3b1145d0b2e1b684ec82a3054444542c9823e0712163c2c7059222040c089448593060c0c7885e80bf158c03c83ab05920b0a000c04b01e6006c02f847f00010b2615e82e906d5057e04180f30036057c247809c80bb012c02e400586720db414582ef076212a419384ef08de0012163c841123a0624472429191d221140c48926848f04742984231816201ea0eaca19053e23d20cac1d50b5a224a018c1bf04ce0652016c031005a01ea117c40904d610920ddc05100f506de1eb87f481cb04f4072826901fd000e001872882cb000c1a94163800629d20aec00307ed034600180d082b3000c431410f8006043a095c0030f2504a600184d2804f000c0134125800629ea08fc00313fd04460018a128213000c4e2407f8006042203ec003089901ee001812a80bb0e3400e847c808b0cac1b34017802205ea001c05d00060304022400380f6005c001874d00fa1ebc3a9807f092212c427e87ac80fb005c3a6864100f60cdc0f38567096626e400080f300fa1d9203fc00301e6006c04b80830f5501ee00b864100061dfc3c682470e9e1dcc079849703d60b4c2a44045802e000c220830d0622112c4d94017808a000c03f801702221d1a00bc07b00fe005c1178125023e1dba092c0450e85047e00180c30f51005e03f80450006005c08884150f5e030c3bc41118eee030c3d6407f8882111c211811f0252000c02280d5061a049418781010c2101ee08f81290006011406a8381088e110418883130f6e1dc43d58745018601ec211863b0c7a0a4431c407b82ca1f4a022c0450f0a01140888163045e1e0a022c381000601143d387b90eda1edc0f5801f0222133a022c045037601ec088807f02c501ee00f8003089604a410787ab04621f4c3cb87d1067a10540ae8159095612cc25884af0f6612dc4dc85230a6611b41e183c505960b741d782190f461e843d8823500f60722022c02906d20b9c022407f845e110422384230f92) (ReplayFast.packedGroup 6 0x4c0e440058046118c15d81ab0582019c1fe82d9000a01ec0228249069a0fcc0ae8449014e09d411c829307e20b8405bc3df02a2022c279818902a5029e072813b081d01ee01181b700f502460b4838d047e059a03dc1ab028a008c23182c1057601dc06a800500f2019c16c83fd00ba0b8403d80e5016e0d7410a8129015901ee17182d907e20b040948241012204240a040058046019c231815b00ba06ac033802307fa051413580b705760b6423180770582011453e81c705260d9c19f83f107be0abc0a78a35050a0544045835703be00140a9406d8fca0d24404406783560514011846305820aec03b822501aa09f402e81950cee186c34f817f0d32029c346816f01fe12b432484c9025a0d0c4a9869b01b60e9c3514023857e06ac16080670d2a019c16086e300ce0b0436e806705821a1c0368a450a2613dc262851701ee125409a845700ce008c15d807700f206ac0a282c101761b241a58199095a132c0b08171053e075435b86b101ca02f4458811b00f608dc07a40bb948a144c262851701ee04d422b88f501761b241a586b10fae066205dca450a2e03dc22b88f50a2613dc2628a0307160fbc1e483cb0d921a9c2d385ab033212b426589e5077a11b41b8847680db019c02e82c10c51019e011806706c2115415d81ab00ba121448f853b0a82142407b84eb00da1b1c3138693149623d426586cf0d5e0a3c16a406d83560aec242891f0a6e131402e806d013204d430684db0c32188c0728a1b0c3d019e01182bb00f206ac02e82c1095218ac24b86df0d961a2434b8135147621ec28984c509ee12b4265816f053e1f9a011c1ab017e02ec15d81ab00ba1afc36183050d761a3c310827b00ce04d45228513098a13dc0cc84ad099605bc0b880230d6a11d413580d7138102ee16080bb0356042405f40bb857606ac02e82c101761cac37f87270c6e1cb437b84a9086204d438f83a305fe039433540bb8d8a06ac05d805d05821afc0da86c1045e15042058a09148a183c216c26f020d06d602e83db085a08bc29d85410a7203dc2058525036a291431a442d85821b02117c5290d1d06d613081b4817f017416086f30c5e1bd43748369026a127a05dc05d05821bcc31786f5045e1ba205bc46306fa056405c89d5052e02dc05d80bf08910e26216838885970cec16541c582460712118c14304610dd61ba850a89b7185c02e85e689a7094c4f14179837605e20a0c6bf0d821a3c0a0864c86e701cc2a3804c85bb227446488cd11a620d416e82cb80962384165836d031e007417e83728537266c14d402980522662263c3ab06d612fe03c84bd85ce011a25ac9d3124912be0d18a2c838b048411d411f823e071221cc439031e06344284439926e062c42b4365839610e40b5423d88c616940db836481730f5c3c3823d046a02e221dca510d4d0d0e096854e864b0c940dd401380260d0c10742ad90d6258c21d88fd067612d425785330956140c4ad895d009612f400e82fd055912d647e886b11c2258a21dc8fd10d6063c4b143ed80f210ea0a5c14b05190e2e1f68a4481570e2c05544038806108a0adc3230845007600e8a3902b503e6097805901f112a61c283870e01080e09b894e838b080c0e240bf824a02fa24fc38710f5065e229849f032d128e28c8115135512864f4849f822a1572158c0650a7e0ac42414497892e11643cc44978dba115436f449186ea01f2244c347000911360e081c30022293a222c82b1066060c414406f891201ba209c4130d7d056e00e815a80870034021443b844e011a035c02500d50916097824486131afc31086c306121ab2219c6790d12185c1848684876b1fb4442829f10fd0dd61ba8178822f10dc08b439586c2247c27082a081ff03fc0ac80ff02210e4e45880bd066a01ea1c4c43307d10a261048289139d0dce19d89a311c10b1e163869c82cb059414d420d841a196208dc11b0c990d9624381f68693064440242418cfa024433b417b80a2021c120817a866b01441208a4f038d035604380d485eb272c4d8423184461f8c4f0843d076a08c414342c78cfa097c3264141826210ea06ac1c5072a0b2203ac1eb13f901760a0807500ba01e43cf80d482af25cc45c80f310e502be1b986be80bb01e402e40ad830a1f9c14f82c680bb01d40a082e70ff614ac05682f502ae02bc160806d06d60cd40b5842903f60f641b2805c866b06ac193c235064e298217ac07513960bd417382db057e0aec0fb87fb0f9a050429580c105820dac0d583f10122111c32686bd0d7e0bec1c941518302060c0a84333866e0cd4199892c850b0e24226829080eb01dc11380cd05b601d2074c361069101d61118141058209f40d58285057601ec1f8819502fa01d4074442f885e1a2a209c6930d9e1abc1c186c687e30dbc34e43998322211a1b4c68907e219f20c2c83906d2061441c417d80f6021c0be4393920e25444b989c3116d01764be8985122e017443c43738d7a0bec326432b8732104a189c68b05fe1a12168c18310c9092e229831e848b1144125417d80a205f202ec18f00b907be18a81ee834f0dcc0d341d588ae0752106c6d905f61b7a0f2c32b03c907c622281ed08be04aa0f2c0130419005e00b807c83c30e4c0348244834f069c531416b82d607840f28313112507960f281e3113905ae168816b121a)))) (q (q (ReplayFast.packedGroup 6 0xefa012c689004a0c5404f83eb0dce196406486e3058217cc049c0ed1412044c04985148193027c37380250cb20444344409f83da009435c8315013e0bcc106409f804a19643448259013e1b8c1e8815f0be5027e16085f3004a1964344805902620c5415c86cb014a02d428c809f041a0c6204fc2c10be6009432c868900b20ae436580a50906019422e8407084e09440f686b9021a047a012c0c90dc6027c405841b04a211944a486b9027a06b434b82c10be604dc373810107fe1a2406b80e713e21b6401284dc8193040c0648697035617cc3448197132a09440834197827a0be436c80e702010326344843101ca1ae204fc2c10be6027c064411f835a1a5a064c2130c56047c16083530d8617cc0998465057a1b7c064819706321b9c2c7820c823f0b041a986c30be60af436f819702072294373409f85ee04e43448465013e03940d686a90d721a5c0ac8253038e14bc2b8827d0d66040c1d481b3023e1c8a0e3c137006e034c101880b016a1b9c0dac519049506be314862b06c218820d3c6290be200f4360418b94ee1a72088c26502620bfc1bd8111086a156a0b0c7e706ba030c084406d82c201b40c7818b1041066e17385631321043626284d90219061e1c8838f14b901e62298079000a017c2f34175835a052a0afc1ab017d01e603c811d823a05d42f3411d8356179a03cc453007a288c13185130a32191426c80b5022e044c08a80c503a2078c0728a270cf5017e0648a22804b102c512400181aa01e425e8079008e03fc012805f0182006c0fd816b0d52063408e815f07ca00044c14025804a0aec21f8186831b261443c897d13020b2c48b4187808e050c4ee828682bf02ec1bb83e5030d055e16982e8829f061c0a781d71251053e0c68398804b26640158024829b066c05f40db83460b0a003c14d0756001c06d84ae829b0eac05f41418106124a084c109088a226c0c088a2825701f411c812a81bb188c31086190c4a0e0c30e405d826e0dca029c59d0701006e00d883d034a006c438886f0282007200dc05d00f20f8c263801d034a053c0d2801b01060ec40a6818f03e6279c06e80f302ae0d1c0298968829b241c48488d912060534244414f85de24140c7814e80bb069400e897112ea25ac0af81f3121500760d2897712da25ec02e890d10ee069c079801c834f21dc0c7897a834b20b444888b711760b2c45a41a1846a02820b8c171010e0fe20b8c8030faa1fca086c0d902e20432054c0a9026600f4158407b88a2068407b807b07d2158421b839c8343114429d855f073d066619085628323144c28c84d9016a1564119404d94ca0132037c06f1351060e1fd832307ae0e320b0c7f10fca06343f54025804a0ad20a0c01f05d212cc4dc84ab09fe07cc267899305fa265a043c1e7028100460b0812b0022059c0434177834606ba0bac2c1017d05a60b781830521059e0ce817482c3067c4ea4145828a0caa0aec14508e9054e0a2849c82a305142904147800a0b0a0a2c1470eae051c3a58145060e264c28084ef028e1d7c1538754829f13f40f98302828f053c0a381450f760b14280850d06021ef20a7c145028e0c2c15584f10a1e0c0423782c50f95051e3e1804b028a0c2c18382a909e211bc16287ce828b1f7c3c587630fb20b2c3e3413f846a1f8a059c177008a0564194832f016202ca09dc3e508d2160a064c03d0266145c28c8495016a032408a811682230dec1d14109888a06240c7888c820b233c44c818f10610376499884f113e24c40af893481430cc405082dd03b60ab2050c1dd01b9017619d8339121900c635f81ef0d8a1b04361805d0bda04dc09d813d027e1ad41348105135e145c28c867d09a2149c084878f04ae287c1178437086a1a7435d83a5006201a41f286ad0222028451081fc820b09a4082413f82761afc02e85ed026e1b1412583ff0d861b0435f85150a4a0da412d840d084204141dd826f0d39041617c81050d7904ee02e85ed0d821b1435f811b094e19f202ec6bf00ba188409a86c10d8a07bc1b4831f0a32149c0d5822e825b1a04343867f059a1a22074c2e3056e0af416b869d0d521a9c34f82cd0d4102162338147057e0af415b82e3085204b409f808504e203a40a2836905be1e540a840e988ce051c2118405139a10a413882bf057a229415b82e3025a04fc042826b001e0b9416b814f01d204ea0a7c14f0336282c105832481d30d0405b818503ca03a4354413b868204ea0a2c5630289054635486eb0de21bb416686ee829f061405b83d8828307a416e413b816e04ea042c26b04e202142018a54810b05040438085034a06840b189cd041d05164ab8369077220620a0c3f7002211e209fc2e3057a0daa09dc6010e16197438287bf0df504b613e8428822f04cc4f6409981320d8408b40ff9126230c41788bf0596230206dc34f06cd035603c89dc805b066c1a0827f0502071401640bf800a06ba05dc0bb017e246c0c78986817f062c0c8892c8177212c445818d10f9029e32b80590d0d01ee1c4841c80ef069c248406789021b12000c00112fd008e08180fe800b008c1718004808b27542244005800e0014011822907fa099c09f8a5108c60aec03c81ab028a01740db812914f20b8414b80ad0811001e002802304520ff413382c1049206ac0bb8077028a0114196800703ee) (q (ReplayFast.packedGroup 6 0x22e00285fa810700142f64075800a180a039c0050c1101ae00285e480b700142fa404b800a181a01ec0ed0db60a9436a4039875600e4173803900ba113c1288143035a07b4059803d01920614012804787ca00fe04580d3029100f601c805d10161e6c15e81ed0c8a00f416d867b004a1a0c342867701f61a0201ec45d0b1d00e6221842908ba06b40f6827d057a26943be815b06820bac0a58163078a02841ae8676802b01741164009857a19f400a80090426003c2b840158012084c1cb8015136e008c01c4015802a00b600285ed0c9a1afc049867c802b002410986c508860f6c1eb83ab1491002600a802d00ba0022016c02d002a041c13e803982ea0baa016c015000a22941738039035a255c0394015802a0b9c00a8005007217dc0168644807308941ae83d708ca00e2016c015044a0f5c2328005005a255c1ae8039835a0ea4092844906fa090c0aa402d802a0894002804707ae1fa40d683ab00b2292403940158d7e193400285ed002a00b402c8131007218dc4d48519016a27ec0d68632807300945228519016a27ec0d6868e805b00142fb862f0dee255c22b84a0802b01740a1844f035a005433e805d06b90056058802d027e0562004c0b1002614ba000c83f123224441b6804b051624540008805002a03fc083803f00d6244c23d848f0106203c02d809709ea00f401c858d001101ae1b68503101e244a029c3a706ea0df40754027827211944a4808e802726dc1608043002603940e0813d01620b0402189b707c6061a009c13d05ce003c00d813d136e112c0d68132801f003c0b283ab027a0b0406580cf030a06b415c8012803f23e4434818f12bd003e09e80cf02ca0b040078027035a04aa007c01f02ae006c1cb833300a604241a380d707ca01d40f58363001e14b429187dd06ad007e173813c802706ec035823a801f006c00f8013001e0b0416e810903ee03cc0ec83e50722010c0128461021d007e00983ab1062063c4674013801e0eac09e8013030a07dc0798123033a0c82009c1570026063c00f81cb00360e5c19b809507ca04ec07c83471271004e0ab83ab0036004c42a81cb10b20f9407c885280270eac186801b003e003c0b2813d072e044c1a3813b03ee222c00980d282270eac186801b094a12cc4dc801f001e072c0b2813d018206140098a3d10d1004e091823502ce0c82007c13d0162055c5268165001e044c0bc81ad028602ca007c157027a278421e87e302ca0b040078169002505e60ab82c1001e004a0b4c143002308d40084165889e04f20abc2c107c504f6160804681e703cc0fd402b80fa0b3c01540f9867a055a079c1f703b20d4419340ed85da195415282fb0cb5038e1b0802480a70e04029859a816f00f405b4049809211c40b940cd80da19da062c19f002d02e61e78219040902de09b8a3b09460312054c5e30bde0bfc2fa40738dd21bcc31785f70df2018c09a807280ff08a4011402b8056059202ec05d028609f41138465044608ac15e8677032a023c4df8645042601fc012842f0d090176066827d044608ac0d68465028605fc16d805c80ff11940ca81ed011d01760ac807f02f10116032838500b9008e01182e300be011413983ab04d2094409e8461014e03240db82c1008e1f9c0478215016e29da022c269027a06b402280b907aa0a5a011c05f027a06b401182e3085205fc053c6850c2e19dc34580790cf9023e076816280bf02a436e80050be2023c372805f01261a1a02fc05f0cae09bc083865680bf1a1c32b80a7004a02a436e808f0dca114c00285f10d4e017c10d86291446145407283cd0a4a1c8436b82f90b41017e04786e501521b7422980050be2038c314805f0d81038e0538025011e1b9435383bb000a17c405486dd026e0b6c3a086d080e701cc05a81b4814f023c34380050be202a436e86e50126195c05382f901e5029e00285f1011e1a1c05486dd0dca024c32b80a701c603ce12686d681c702a436e808f0dca114c00285f1026e0c6c28984d90126195c4e480e50d6e05a44f1409385fe024a053c6e504c210ea047c005014e110c35381ed0d6e1a1c129808f101a04f413980e3034e011c0f88810811f029c0f686b70cae036422186a70d0e094c00285f105ce023c0d380f8814f029c31480a9092e1b7400285f11446144c26c879b0d4e03cc09c826d0d6e202c44a82230d0e1b5c358825313dd03ce0538629000a02a436e879b0d4e17c424b8a230a2a146c32b80f30d0e109417986d681e7097c34340a781521b7424b86c1000a17c402f89d9110e029a054c0050be20adc36086c905ca18a416b80a881db07040bd848a81af0254069c08b031e0b4204ac92d05ba222c2b180c101a625ec043898d098e03cc06b80951315035e19d898e8143028406b81e901d9040e5158103026502ae2f186470ca2193432580ab0c9d061e50389e080ef013c03b4167809e059a095c1190389048e091812a823f048c08f417b8582061a0afc229047902e611280b8828b0e6c0a2415b88b6056a099c0b1051104ae08c817a823f046419a4113837e0822086c1a102d5040e1648207025503b60e981eb111d035e16e82ad03a20282064ca2906b9027e04f862c815302a4368409f8bea1b3405486d2804b1a2401286df010a1b9c17282bd057e0adc31586e30be61b2c099835306f6) (ReplayFast.packedGroup 6 0x8a41fa8009018a011e0ca8004807f028c413401d8352006a00ac2b701ae005200bc03f07c20bc401f801d002e011c0c2403f803a042400b803f0396012c024821d09ae1354258814106ae29ac4a381811105012600e804904fa03042b181608097066c012403f800a007400b810903d600fa024c01d02fd00ee0fa81cd000900d60fb80a10009005e0bf825101910056326801380061aec36282450105003e0b581fb000b03a4002400b933e1454292851b0a26136409b845907fe03f4215881f09be231c12e85351376015c04081730372130c26089b90a46026c1e0800b03fd00364cf85150a3604dc024808d103d002e1e78279133e1454292851701ee134424a851308b208642718a1913ae02e447a83b3010200ec1af87db097612e44dc8523099a02741e181bd028a10aa002c6770006002c00284290d55002e208809300160014083400b8c921a9425386aa800b1a94128800501de000c088800b016609d41e882fb074e1c62005c00b080e0a04211400b801609ac352800308b20014128800d050209fc13e82510196012c06c84010f22144c26c89f113c6022c0b781a30352073c0308612801b0f4417d86a28017001400580590125002e04986a50016146405a80a50d3d002e35289f5000500160028017049a0024002800f0d4a09f400b880b001a094413480150026002c17c80df024e144c26c8a2713c606c40b781a9039e068c1ad803505350016002827d0c92202c355400580a20944352841106f62724002865f074e09d2002c6a504a201441bd89c9000a0f34351400584d21a6c028809307fe094435280050ac628040c8816f0fcd014635281370125004e13e82510d4a004c007807500d611641c2880b04d202cc065878f04ee0ffc2a0853702a2102c26c83c71402042c09a8a27012a019c0d889cf07a602c2009c0130c92039c13f810080271a9409b827d04a201cc324880b00a20054009800b001a0ffc06f806508a6289417c89c90a260a740c48a1080a31a9402e871100a21c3202ec38500ee150402e878f0e3101de35284590a9901761c286a508b213742a0878f143e1c244f1818900b901ce128826904d6005c32f83450cc9019e04a82db012d018e0d4800880bf22640f5892a80bb0034059871b09361c42029c6c506f6000a021c0e30007000c02f403d80061a1a01cc003035d00ce00180da8063000c075402f800600c2014c0030259009e00180668047000c24b40218006046a00ec0030299006e0018146802f000c331401580061c1a009c0030e1d003e0018072801b000c38e400b80061c5a004c0bf00070eac1d483ad057200240068003035a07ec0fb826704fe043c0768486801300e40068003136e0024006800e801300340018013057a00240df8a5b05d61f8c4e589cf0016093a004c00d00060af4004801505720eb414a80ad001615c40314015872e1914345867b0d0a165c2c9831c801b00340018013057a017413e8433035a0a0c13e800307da017401c8465001a004c15e817f020e01b402981f905720eac1d48017029e0c2401e829f13120dfc1da400d843e000e0d6800d0006006c00982bd01c20b54175400d8036158c0098015078a01f400280a10026005400d8563078a01f40018023001a08d41ae80ce8037017400180230036119401c8143035a14ac048401b8006008c021835508ca06b408140038052000c007c037001e004c15e8025023a1a1422b8473057219fa001c3ab00260af401280030cee1a74352809308ae288c28982b9035a1a7c08a868c8007006c014824700260eac01280a10006085c043830f0462112c069802700b2192a001c02902e2006c4e58991048e004c1d580250182008c1cb81a5003a07cc1de890911b2008414f8901057209fc001401b8052004c15e82eb051a0f1400d80cf000a0d74050810d089900a613e8023875a00bc0d683ab02fe00a40118013057a049403182eb05060f7403b8392805f0af401c8125014d00a6011802f040205ac014402f832a00a60148125000a0332011c039024a004c00a82bd078a0ddc0534013802608a40d682b9044a01741098039057a0e5c03f802d05b20fc405580dd0826031c04f4013875611840d68183072e00bc5288013004500be23082b9057a12fc0d6802f007200b417382d900c60b8405680f302260dba017c3ab08c20ae40944013802602f200bc017005e00cc0be40138ac601740094115898a13dc25684cb02de0a3c05640bd80ba0bd2051c807031e1fba00dc01b00fb206c40187e9102e0b2c40a4063851a0c441754061933602f41ee8061076e16a40f0814a80c30f7403e82b305a901561b0845500aa150c2ab8a5280ab123424c8117022a27e2024c2ff133e1454292851b0a26136428f845304ee10ac46380d901fa0ffc26f8055083e0ecc051806302ba0184024412580ba113a089c365014103fe098812f011d03ee1b088ac80a30be44ca402d805a1b12020c051008100360e081c3001a05b2031c27b00c6054a002c005031502a600280a88157001405540f9800a0d6204fc005013d03b60028a5c81b7001406d40eb800a05da017c005005d010600280408087001402140d7800a11aa069c00508fd033e0028956819700142ff40b3800a182a058c0050bf9025e0028604812b00142f04093800a17a2047c0050bf1))) (q (q (ReplayFast.packedGroup 5 0x264047400b801e001c2b8800b0f36112a005c0230022009417880070d0a000c0138007001602a446f8a230d1610542b2400b8006009c0038255009a03ec28b8437070e03dc23e868b0776105c002818d04ce191408e8679001619ea007c2130022009401382f1000e004c18b800f04ce191425a80050626079c46540138426003c008802505e200241288003006e009c00381930c8a19ec08e868501fe12d4500887b00de237c28c843503d2149c0c88511074100460128027000e004401e8013023a1a1402281370cfe0a8c1478030802700dc2b880e5000e00f433d86850cf201c400282f711a100460088007085a0ee2008c563004a009c1788007019e01f4413827d031a209420c84290d15001e00480018026001c1f082f1004e000413e814e80030044000827f0502001c009802707c20bc400b8035002a006400282670036000c0c28105007e06740cf80c3090e0a3411082b70c4a0b34311401b800e004c01383e105e200ac0c24019810e017a00ac0070026009c1f082f10531004600b801d000e0f8417880010026009c14c8033000e0f84178828f07c2008c001827f0502009c150839509d2139c21b85190aa614ec1f38441002a09c4002801103a6007a00ac0030dc227d402d40138026014c221801300a6021435f80830006005440582c70c9a0f4417980ae802b004c02980850036005c0d4800707c20bc4109827d0031004e00980050006005c0418015010a117c00d86bf035227d40b7851309b2163c0f686bd09a61ad200ac013002a0014003800308aa0f843628261077601ec01782b70d76287c29d83af0a71005600383e1002e111c1ed823100d20b9400d40138026084c00a82710001005601c826f002a00b2000c00707c20bc400b8001136a0072009c4430072001c1f082f104fa09bc4bc80d70042004c15b802e8073001c1f082f102fe000601580010032084c01c89b50422271c0164039800e053c013c3e100850066000819d06ee0344113811f008d000600383e1029e00640428027000200141dd80ba8003001c1f0814f003202140138039005601b40c981cb0002099408380f880330674015803b0506053c0368193000e0f8417580190396041c000802104ca110c0134019802e0e4c116400180821f6c25b84ab00320002020c0170872236a01dc00707c2005c4da82eb051a001c1f08377029e010c1bc402b833a066409081190056035400b803b0246083c21e828680570104505819f0ac60a0401582e50065001e024827f04fa0094231804b006a004411a8167000e057a025c025002e0b8c031801a8083013c0204049804a05fc0078463044a) (ReplayFast.packedGroup 2 0x10a413e80090002158c06781708023001c30b400f800e19f4005c00b000e0b5c15b802880170094008800b0026001c01e864501fe0ee404c800f00aa18c2009c2f1004a009c00585630026004400384430c8a0c4c41240138016001c067400b80220094003800b0006191434280ff0131003e01e864501fe)) (q (ReplayFast.packedGroup 1 0x1a2c0678313014e01e422c89d9016e022407880f5001a190a007c009000e000433e80a714a2002a004c2e3001d00062218000800b001c33e4001800a) (ReplayFast.packedGroup 0 0x1400582e70012003c2b1800700020044001802d0d0a191408e85930b2e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14061 : (runProg 6 (evenMask 217) (s14061,get4 s14061 0) p14061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h82 h84 h86 h88 h96 h98 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u98 Z1951 98) 102) 104)
  have u110 := (R u104 (R u102 (R u98 Z1961 98) 102) 104)
  have u118 := (R u104 (R u102 (R u98 Z1962 98) 102) 104)
  have u70 := (R u104 (R u102 (R u98 Z1963 98) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14061 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6751 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1369,(R u63 Z3140 63),(R Z4816 u100 100)⟩,⟨⟨(R u1 Z414 1),(R (R Z7007 u70 70) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 (R u88 Z1647 88) 96),Z3378,(R (R (R Z5202 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z7229 u82 82),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,(R (R Z2369 u38 38) u42 42),Z3701,Z5486⟩,⟨⟨Z1082,(R Z7727 u110 110),Z1082,Z1082⟩,(R Z2776 u38 38),Z4046,(R Z6200 u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6837 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1423,Z3201,(R (R (R Z4927 u20 20) u84 84) u100 100)⟩,⟨⟨Z512,(R Z7069 u74 74),Z512,Z512⟩,(R (R (R Z1839 u34 34) u40 40) u44 44),Z3458,(R (R Z5229 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7271 u82 82) u101 101) u122 122),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2509 49),Z3765,Z5699⟩,⟨(R u88 Z1161 88),(R (R Z2882 u24 24) u40 40),(R (R (R Z4214 u20 20) u84 84) u100 100),(R Z6328 u105 105)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z6908 u70 70) u82 82),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1490,(R u127 Z3251 127),Z5050⟩,⟨⟨Z565,(R (R Z7124 u74 74) u110 110),Z565,Z565⟩,(R u104 (R u102 Z2072 102) 104),Z3522,(R (R (R Z5274 u20 20) u84 84) u100 100)⟩,⟨⟨(R u79 Z789 79),(R Z7432 u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u49 Z2595 49),Z3831,Z5996⟩,⟨Z1282,(R Z2989 u42 42),Z4406,(R Z6620 u101 101)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z6943 u70 70),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1518,(R u127 Z3295 127),Z5111⟩,⟨⟨Z643,(R Z7190 u82 82),Z643,Z643⟩,(R u108 Z2278 108),Z3613,(R (R Z5309 u20 20) u84 84)⟩,⟨⟨Z917,(R Z7631 u122 122),Z917,Z917⟩,Z2664,Z3877,(R (R Z6096 u70 70) u118 118)⟩,⟨Z1299,Z3071,Z4737,(R (R Z6712 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6762 u82 82) u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1388 u95 95),(R u127 Z3154 127),Z4823⟩,⟨⟨Z460,(R (R Z7034 u70 70) u118 118),Z460,Z460⟩,(R u49 (R u1 Z1675 1) 49),Z3395,(R (R (R Z5206 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z7235 u82 82),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,(R u63 (R u15 Z2420 15) 63),Z3719,Z5531⟩,⟨⟨Z1086,(R (R Z7792 u110 110) u118 118),Z1086,Z1086⟩,(R u63 Z2824 63),Z4110,(R (R Z6228 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1433 96),(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R Z4934 u20 20) u84 84)⟩,⟨⟨(R u15 Z519 15),(R Z7096 u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1893 u38 38),Z3467,(R (R Z5233 u20 20) u84 84)⟩,⟨⟨(R u79 Z753 79),(R (R Z7290 u82 82) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u113 Z2530 113),Z3774,(R Z5785 u100 100)⟩,⟨(R Z1181 u95 95),(R u104 (R u88 Z2895 88) 104),(R (R Z4242 u20 20) u84 84),(R Z6464 u101 101)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1495 u95 95),(R u127 Z3257 127),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z7151 u74 74) u101 101) u122 122),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z2108 u42 42),Z3542,(R (R Z5289 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z7485 u110 110) u122 122),Z811,Z811⟩,(R u49 Z2608 49),Z3848,(R Z6028 u122 122)⟩,⟨Z1287,(R u63 Z3019 63),Z4498,(R (R Z6628 u101 101) u122 122)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6968 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 Z1529 96),Z3320,(R Z5153 u100 100)⟩,⟨⟨(R u79 Z656 79),(R (R Z7198 u82 82) u110 110),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u108 Z2287 108),Z3656,(R (R Z5317 u86 86) u100 100)⟩,⟨⟨(R Z965 u84 84),(R (R Z7663 u101 101) u110 110),(R Z965 u84 84),(R Z965 u84 84)⟩,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3895,(R Z6108 u74 74)⟩,⟨Z1303,Z3093,(R (R Z4770 u20 20) u84 84),(R Z6719 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6807,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1393 u95 95),Z3177,Z4916⟩,⟨⟨Z473,(R (R Z7041 u74 74) u82 82),Z473,Z473⟩,Z1770,Z3417,(R (R Z5214 u20 20) u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z7240 u82 82) u101 101),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3756,Z5565⟩,⟨Z1096,(R u127 Z2841 127),Z4174,Z6252⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6898 u70 70) u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1470,(R u63 Z3234 63),(R Z4948 u86 86)⟩,⟨⟨(R u79 Z544 79),(R (R Z7106 u74 74) u122 122),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z2002 u40 40),Z3493,(R (R Z5244 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z7335 u101 101),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3810,Z5834⟩,⟨Z1235,(R u49 Z2920 49),(R Z4258 u86 86),Z6500⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6921 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1500,(R u63 Z3266 63),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u108 Z610 108),(R (R Z7171 u74 74) u122 122),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u108 Z2224 108),Z3575,(R (R Z5300 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7574 u110 110),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2624 113),Z3861,(R Z6040 u70 70)⟩,⟨Z1291,(R u63 Z3036 63),Z4626,(R (R Z6668 u105 105) u118 118)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6978 u70 70) u110 110),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u96 Z1539 96),Z3325,Z5179⟩,⟨⟨Z688,(R Z7215 u82 82),Z688,Z688⟩,Z2319,Z3666,(R Z5337 u86 86)⟩,⟨⟨Z1025,(R (R Z7676 u105 105) u118 118),Z1025,Z1025⟩,(R u49 Z2719 49),(R (R Z3982 u20 20) u84 84),(R (R Z6148 u74 74) u105 105)⟩,⟨Z1307,(R Z3097 u44 44),(R (R Z4781 u20 20) u84 84),(R (R Z6729 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1404,Z3197,(R (R Z4922 u20 20) u84 84)⟩,⟨⟨(R Z482 u42 42),(R (R Z7050 u74 74) u82 82),(R Z482 u42 42),(R Z482 u42 42)⟩,(R (R Z1814 u97 97) u100 100),Z3439,(R (R Z5222 u20 20) u84 84)⟩,⟨⟨(R u79 Z742 79),(R (R Z7246 u82 82) u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2476 u40 40) u44 44),Z3761,Z5580⟩,⟨(R Z1154 u24 24),Z2860,(R (R Z4194 u20 20) u84 84),(R Z6280 u110 110)⟩⟩,⟨⟨⟨Z146,(R (R Z6902 u70 70) u82 82),Z146,Z146⟩,Z1480,(R u63 Z3247 63),(R Z5020 u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z7115 u74 74),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u104 (R u102 Z2059 102) 104),Z3503,(R (R Z5256 u20 20) u84 84)⟩,⟨⟨(R u79 Z785 79),(R (R Z7386 u105 105) u118 118),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u49 Z2546 49),Z3827,Z5890⟩,⟨Z1248,Z2972,(R Z4298 u86 86),(R Z6600 u122 122)⟩⟩,⟨⟨⟨Z261,(R (R Z6931 u70 70) u122 122),Z261,Z261⟩,Z1508,(R u63 Z3272 63),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z7176 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u108 (R u106 Z2271 106) 108),Z3589,(R (R Z5305 u20 20) u84 84)⟩,⟨⟨(R Z886 u20 20),(R Z7604 u122 122),(R Z886 u20 20),(R Z886 u20 20)⟩,(R u113 Z2635 113),Z3866,(R (R Z6080 u70 70) u105 105)⟩,⟨Z1295,(R u127 Z3057 127),Z4694,(R (R Z6699 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u104 (R u88 Z398 88) 104),(R Z6989 u70 70),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R u63 (R u15 Z1572 15) 63),Z3357,(R (R (R Z5195 u20 20) u84 84) u86 86)⟩,⟨⟨Z692,(R Z7224 u82 82),Z692,Z692⟩,Z2351,Z3683,(R (R Z5381 u86 86) u100 100)⟩,⟨⟨(R Z1072 u86 86),(R Z7685 u118 118),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2762,Z4018,(R (R Z6168 u74 74) u122 122)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R u108 Z3117 108),(R Z4795 u86 86),(R Z6737 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6752 u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1370,(R u127 Z3151 127),Z4818⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7025 u70 70) u105 105) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 (R u88 Z1649 88) 96),Z3392,(R (R (R Z5203 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z7230 u82 82) u101 101),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z2401,Z3703,Z5518⟩,⟨⟨Z1083,(R (R Z7729 u110 110) u122 122),Z1083,Z1083⟩,(R Z2778 u38 38),(R (R Z4054 u20 20) u84 84),(R (R Z6204 u82 82) u101 101)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6838 u122 122),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1426 96),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R Z4929 u20 20) u84 84)⟩,⟨⟨(R u15 Z513 15),(R (R Z7080 u74 74) u118 118),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1843 u40 40) u44 44),Z3460,(R (R Z5230 u20 20) u84 84)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z7281 u82 82) u105 105) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2515 49),Z3769,(R Z5779 u100 100)⟩,⟨(R u88 Z1162 88),(R (R Z2883 u24 24) u40 40),(R (R Z4222 u20 20) u84 84),(R Z6428 u105 105)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z6911 u70 70) u82 82) u105 105),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,Z1491,(R u127 Z3253 127),Z5053⟩,⟨⟨Z579,(R (R Z7126 u74 74) u118 118),Z579,Z579⟩,(R u104 (R Z2081 u100 100) 104),Z3524,(R (R (R Z5275 u20 20) u84 84) u100 100)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z7442 u118 118),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u49 Z2596 49),Z3832,(R Z6000 u101 101)⟩,⟨Z1283,(R Z2990 u42 42),Z4438,(R (R Z6623 u101 101) u118 118)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6944 u70 70) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1519,(R u127 (R u96 Z3297 96) 127),Z5112⟩,⟨⟨(R u79 Z645 79),(R Z7191 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u108 (R u106 Z2280 106) 108),Z3620,(R (R Z5310 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R Z7632 u118 118) u122 122),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2669 u20 20),Z3880,(R (R Z6099 u70 70) u122 122)⟩,⟨Z1300,Z3082,(R (R Z4751 u20 20) u84 84),(R (R Z6713 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6763 u82 82) u122 122),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1389 u95 95),(R u127 Z3165 127),Z4825⟩,⟨⟨Z465,(R (R (R Z7036 u70 70) u118 118) u122 122),Z465,Z465⟩,(R u49 (R u1 Z1678 1) 49),Z3397,(R (R (R Z5207 u20 20) u84 84) u86 86)⟩,⟨⟨(R u15 Z726 15),(R (R Z7236 u82 82) u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3735,(R Z5548 u100 100)⟩,⟨⟨Z1093,(R (R (R Z7842 u105 105) u118 118) u122 122),Z1093,Z1093⟩,(R u63 Z2826 63),(R (R Z4122 u20 20) u84 84),(R (R Z6231 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6886 u70 70) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1439 96),(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R Z4935 u20 20) u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z7098 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1894 u38 38),Z3488,(R (R Z5234 u20 20) u84 84)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z7291 u82 82) u122 122),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u113 Z2531 113),Z3794,(R Z5786 u100 100)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u104 (R u88 Z2904 88) 104),(R (R Z4243 u20 20) u84 84),(R Z6472 u105 105)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1496 u95 95),(R u127 Z3258 127),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u108 Z600 108),(R (R Z7167 u74 74) u110 110),(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z2212 u44 44),Z3553,(R (R Z5290 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7486 u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2610 49),Z3854,(R (R Z6031 u70 70) u74 74)⟩,⟨Z1288,(R u63 Z3023 63),Z4510,(R (R Z6659 u105 105) u110 110)⟩⟩,⟨⟨⟨Z349,(R (R Z6970 u70 70) u122 122),Z349,Z349⟩,(R u96 Z1530 96),Z3321,(R Z5155 u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z7199 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u108 (R Z2293 u100 100) 108),Z3658,(R (R Z5330 u86 86) u100 100)⟩,⟨⟨(R Z966 u84 84),(R (R Z7665 u101 101) u118 118),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z3911 u86 86),(R Z6120 u74 74)⟩,⟨Z1304,(R Z3094 u44 44),(R (R Z4771 u20 20) u84 84),(R Z6720 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z6817 u122 122),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1394,Z3182,Z4917⟩,⟨⟨Z476,(R (R Z7042 u74 74) u82 82),Z476,Z476⟩,Z1789,Z3418,(R (R Z5218 u20 20) u84 84)⟩,⟨⟨(R u15 Z732 15),(R (R Z7242 u82 82) u105 105),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3758,Z5574⟩,⟨Z1129,(R u127 Z2852 127),(R (R (R Z4189 u20 20) u84 84) u86 86),Z6260⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1471,(R u63 Z3237 63),(R Z4956 u100 100)⟩,⟨⟨(R u79 Z545 79),(R Z7107 u74 74),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u104 Z2009 104),Z3495,(R (R Z5245 u20 20) u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z7337 u105 105),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u49 Z2542 49),Z3813,Z5856⟩,⟨Z1236,(R u49 Z2921 49),(R Z4266 u86 86),(R Z6512 u105 105)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R (R Z6926 u70 70) u105 105),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,Z1505,(R u63 Z3267 63),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u108 Z611 108),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u108 Z611 108),(R u108 Z611 108)⟩,Z2235,Z3578,(R (R Z5302 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7577 u122 122),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2632 113),Z3862,(R Z6056 u70 70)⟩,⟨Z1292,(R u63 Z3037 63),Z4634,(R (R Z6672 u105 105) u122 122)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z6979 u70 70),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u96 Z1542 96),Z3326,Z5186⟩,⟨⟨Z689,(R Z7216 u82 82),Z689,Z689⟩,(R (R (R Z2342 u101 101) u105 105) u110 110),Z3668,(R (R Z5378 u86 86) u100 100)⟩,⟨⟨Z1046,(R Z7682 u110 110),Z1046,Z1046⟩,(R u113 Z2739 113),(R Z3986 u86 86),(R (R Z6156 u74 74) u110 110)⟩,⟨Z1308,(R u108 Z3105 108),(R (R Z4782 u20 20) u84 84),(R (R Z6731 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6827 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1410,Z3198,(R (R Z4923 u20 20) u84 84)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z7051 u74 74) u82 82) u118 118),(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R Z1815 u97 97) u100 100),Z3445,(R (R Z5223 u20 20) u84 84)⟩,⟨⟨(R u79 Z743 79),(R (R Z7247 u82 82) u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2477 u44 44),Z3762,Z5583⟩,⟨(R u88 Z1156 88),Z2870,(R (R Z4198 u20 20) u84 84),Z6284⟩⟩,⟨⟨⟨Z152,(R (R Z6904 u70 70) u82 82),Z152,Z152⟩,Z1481,(R u127 Z3248 127),Z5035⟩,⟨⟨(R u79 Z556 79),(R (R Z7116 u74 74) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u104 (R u102 Z2060 102) 104),Z3505,(R (R (R Z5269 u20 20) u84 84) u100 100)⟩,⟨⟨(R u79 Z786 79),Z7412,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u49 Z2548 49),Z3828,Z5918⟩,⟨Z1259,Z2978,(R Z4302 u86 86),(R (R Z6607 u101 101) u105 105)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6934 u70 70),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1509,(R u127 Z3291 127),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z7177 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u108 (R u106 Z2272 106) 108),Z3591,(R (R Z5306 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z7611 u101 101) u122 122),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u113 Z2636 113),Z3874,(R (R Z6088 u70 70) u110 110)⟩,⟨Z1296,(R u127 Z3062 127),Z4706,(R Z6704 u118 118)⟩⟩,⟨⟨⟨Z406,(R (R Z6990 u70 70) u118 118),Z406,Z406⟩,(R u63 (R u15 Z1573 15) 63),Z3372,(R (R (R Z5196 u20 20) u84 84) u86 86)⟩,⟨⟨Z694,(R (R Z7225 u82 82) u118 118),Z694,Z694⟩,Z2352,Z3684,(R Z5421 u100 100)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7687 u118 118) u122 122),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2768,Z4030,(R Z6172 u82 82)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R Z3119 u122 122),Z4799,(R (R Z6744 u74 74) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6753 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1371,(R u127 Z3152 127),Z4820⟩,⟨⟨(R u65 Z446 65),(R (R Z7031 u70 70) u110 110),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 (R u88 Z1650 88) 96),Z3393,(R (R (R Z5204 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z7232 u82 82) u105 105),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R u63 (R u15 Z2411 15) 63),Z3704,(R Z5522 u100 100)⟩,⟨⟨Z1084,(R Z7730 u118 118),Z1084,Z1084⟩,(R u63 Z2814 63),Z4090,(R (R Z6212 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6878 u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1427 96),(R (R Z3226 u110 110) u122 122),(R (R Z4931 u20 20) u84 84)⟩,⟨⟨(R u15 Z517 15),(R (R Z7081 u74 74) u122 122),(R u15 Z517 15),(R u15 Z517 15)⟩,Z1886,Z3463,(R (R Z5231 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),(R (R Z7287 u82 82) u110 110),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2518 49),Z3771,(R Z5782 u100 100)⟩,⟨(R u88 Z1165 88),(R (R Z2884 u24 24) u40 40),(R (R Z4230 u20 20) u84 84),(R Z6448 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z6913 u70 70) u82 82) u110 110),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,Z1492,(R u127 Z3254 127),(R (R (R Z5057 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z587 u44 44),(R (R Z7127 u74 74) u122 122),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z2104 u42 42),Z3536,(R (R (R Z5276 u20 20) u84 84) u100 100)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z7459 u118 118),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u49 Z2597 49),Z3842,(R Z6008 u105 105)⟩,⟨Z1285,(R Z2991 u42 42),Z4454,(R (R Z6624 u101 101) u118 118)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6945 u70 70) u122 122),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1520,(R u127 (R u96 Z3299 96) 127),Z5114⟩,⟨⟨(R u79 Z647 79),(R Z7193 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u108 (R u106 Z2281 106) 108),Z3649,(R (R Z5311 u20 20) u84 84)⟩,⟨⟨(R Z941 u20 20),(R Z7641 u118 118),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2670 u20 20),Z3881,(R (R Z6100 u70 70) u122 122)⟩,⟨Z1301,Z3086,Z4754,(R (R Z6714 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6781,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1390 u95 95),(R u127 Z3166 127),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z470,(R (R Z7038 u74 74) u82 82),Z470,Z470⟩,(R u49 (R u1 Z1679 1) 49),Z3399,(R (R Z5208 u20 20) u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z7237 u82 82) u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u127 (R u79 Z2437 79) 127),Z3745,Z5561⟩,⟨⟨Z1094,(R (R (R Z7851 u110 110) u118 118) u122 122),Z1094,Z1094⟩,(R u127 Z2834 127),(R Z4149 u100 100),(R (R Z6232 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6889 u70 70) u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1444 u84 84),(R u63 Z3232 63),(R (R Z4936 u20 20) u84 84)⟩,⟨⟨(R u79 Z539 79),(R Z7104 u74 74),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1896 u38 38),Z3489,(R (R (R Z5237 u20 20) u84 84) u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u113 Z2533 113),Z3797,(R Z5788 u100 100)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u104 (R u88 Z2905 88) 104),(R (R Z4246 u20 20) u84 84),(R Z6488 u118 118)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6917 u70 70),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1497 u95 95),(R u127 (R Z3263 u95 95) 127),(R (R (R Z5063 u20 20) u84 84) u100 100)⟩,⟨⟨(R u108 Z601 108),(R (R (R Z7169 u74 74) u110 110) u122 122),(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z2214 u44 44),Z3559,(R (R Z5291 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7488 u118 118) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2621 113),Z3858,(R (R Z6032 u70 70) u74 74)⟩,⟨Z1289,(R u63 Z3024 63),(R Z4558 u100 100),(R Z6664 u105 105)⟩⟩,⟨⟨⟨Z353,(R Z6971 u70 70),Z353,Z353⟩,Z1536,Z3323,(R Z5156 u100 100)⟩,⟨⟨(R u79 Z660 79),(R (R Z7200 u82 82) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2295,Z3661,(R Z5332 u86 86)⟩,⟨⟨(R Z967 u84 84),(R (R Z7666 u101 101) u122 122),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u49 Z2706 49),Z3959,(R Z6136 u74 74)⟩,⟨Z1305,(R Z3095 u44 44),(R (R (R Z4774 u20 20) u84 84) u100 100),(R (R Z6727 u70 70) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6821 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1397,Z3194,Z4920⟩,⟨⟨Z480,(R (R Z7044 u74 74) u82 82),Z480,Z480⟩,(R (R Z1812 u97 97) u100 100),Z3434,(R (R Z5219 u20 20) u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z7244 u82 82) u110 110),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2454,Z3759,Z5577⟩,⟨(R Z1150 u24 24),Z2855,(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z6264 u101 101)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1478,(R u63 Z3238 63),(R Z4969 u100 100)⟩,⟨⟨(R u79 Z550 79),(R (R Z7110 u74 74) u101 101),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2029 u101 101),Z3496,(R (R (R Z5248 u20 20) u84 84) u100 100)⟩,⟨⟨(R u15 Z765 15),(R Z7339 u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u49 Z2543 49),Z3823,Z5870⟩,⟨Z1241,(R u113 Z2953 113),(R Z4282 u86 86),(R Z6532 u122 122)⟩⟩,⟨⟨⟨Z249,(R Z6929 u70 70),Z249,Z249⟩,Z1506,(R u63 Z3269 63),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R Z612 u74 74),(R Z7173 u82 82),(R Z612 u74 74),(R Z612 u74 74)⟩,(R Z2241 u105 105),Z3585,(R (R Z5303 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7586 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2633 113),Z3863,(R (R Z6071 u70 70) u101 101)⟩,⟨Z1293,(R u127 Z3050 127),Z4642,(R Z6692 u110 110)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6980 u70 70) u118 118),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R Z1551 u86 86),Z3327,(R (R (R Z5193 u20 20) u84 84) u86 86)⟩,⟨⟨Z690,(R Z7218 u82 82),Z690,Z690⟩,(R (R (R Z2343 u101 101) u105 105) u110 110),Z3670,(R (R Z5379 u86 86) u100 100)⟩,⟨⟨(R Z1070 u86 86),(R (R Z7683 u110 110) u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2744 113),Z3994,(R Z6160 u74 74)⟩,⟨(R (R Z1335 u74 74) u82 82),(R u108 Z3107 108),(R (R Z4783 u20 20) u84 84),(R Z6735 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6828 u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1420 u20 20) u32 32),Z3199,(R (R Z4924 u20 20) u84 84)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z7052 u74 74) u82 82) u122 122),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1817 u97 97),Z3452,(R (R (R Z5225 u20 20) u84 84) u100 100)⟩,⟨⟨(R u79 Z744 79),(R (R Z7263 u82 82) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2478 u40 40),Z3763,Z5585⟩,⟨(R u88 Z1158 88),(R Z2880 u40 40),(R (R Z4202 u20 20) u84 84),(R Z6288 u118 118)⟩⟩,⟨⟨⟨Z159,(R (R Z6905 u70 70) u82 82),Z159,Z159⟩,Z1482,(R u127 Z3249 127),Z5046⟩,⟨⟨(R u79 Z557 79),(R (R Z7117 u74 74) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u104 (R u102 Z2070 102) 104),Z3506,(R (R (R Z5272 u20 20) u84 84) u100 100)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z7419 u110 110),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R u49 Z2550 49),Z3829,(R Z5956 u70 70)⟩,⟨Z1260,Z2980,(R Z4310 u86 86),(R (R Z6615 u101 101) u110 110)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6935 u70 70),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1510,(R u127 Z3292 127),(R Z5105 u100 100)⟩,⟨⟨(R u15 Z632 15),(R (R Z7186 u82 82) u118 118),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u108 Z2274 108),Z3595,(R (R Z5307 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R (R Z7629 u110 110) u122 122),(R Z888 u20 20),(R Z888 u20 20)⟩,Z2647,Z3875,(R Z6092 u70 70)⟩,⟨Z1297,(R u127 Z3063 127),Z4714,(R Z6708 u122 122)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z6991 u70 70) u122 122),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 (R u88 Z1643 88) 96),Z3375,(R (R (R (R Z5198 u20 20) u84 84) u86 86) u100 100)⟩,⟨⟨Z695,(R (R Z7226 u82 82) u122 122),Z695,Z695⟩,Z2358,Z3686,Z5428⟩,⟨⟨Z1075,(R Z7709 u101 101),Z1075,Z1075⟩,Z2771,Z4034,(R Z6184 u82 82)⟩,⟨Z1364,(R u63 Z3127 63),Z4813,(R (R Z6747 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6761 u82 82),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1382,(R u127 Z3153 127),Z4821⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7033 u70 70) u110 110) u122 122),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R Z1655 u95 95) 96),Z3394,(R (R (R Z5205 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R (R Z7234 u82 82) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,(R u63 (R u15 Z2417 15) 63),Z3716,Z5529⟩,⟨⟨Z1085,(R (R Z7732 u118 118) u122 122),Z1085,Z1085⟩,(R u63 Z2815 63),Z4106,(R (R Z6220 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6881 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1432 96),(R (R Z3227 u110 110) u118 118),(R (R Z4933 u20 20) u84 84)⟩,⟨⟨(R u15 Z518 15),(R Z7095 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1892 u38 38),Z3465,(R (R Z5232 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2524 49),Z3773,(R Z5784 u100 100)⟩,⟨Z1171,(R (R Z2885 u24 24) u40 40),(R (R Z4241 u20 20) u84 84),Z6460⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R (R Z6914 u70 70) u82 82),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,(R Z1494 u95 95),(R u127 Z3255 127),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R Z588 u44 44),(R (R Z7144 u74 74) u122 122),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z2107 u42 42),Z3538,(R (R Z5288 u20 20) u84 84)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z7477 u105 105) u118 118),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u49 Z2598 49),Z3847,(R Z6024 u118 118)⟩,⟨Z1286,Z3018,Z4494,(R (R Z6627 u101 101) u122 122)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6967 u70 70) u110 110),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 Z1527 96),(R u127 (R u96 Z3300 96) 127),(R Z5152 u100 100)⟩,⟨⟨(R u79 Z648 79),(R (R Z7196 u82 82) u105 105),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u108 (R u106 Z2284 106) 108),Z3654,(R (R Z5312 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z7642 u122 122),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3883,(R (R Z6104 u74 74) u82 82)⟩,⟨Z1302,(R Z3092 u44 44),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z6716 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6791 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1392 u95 95),Z3175,(R Z4911 u100 100)⟩,⟨⟨Z471,(R (R Z7040 u74 74) u82 82),Z471,Z471⟩,Z1765,Z3412,(R (R (R Z5212 u20 20) u84 84) u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z7239 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3746,Z5563⟩,⟨⟨Z1095,(R (R Z7852 u118 118) u122 122),Z1095,Z1095⟩,(R u127 Z2840 127),Z4170,Z6248⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6890 u70 70) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1469,(R u63 Z3233 63),(R (R Z4942 u86 86) u100 100)⟩,⟨⟨(R u79 Z543 79),(R (R Z7105 u74 74) u118 118),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z2001 u40 40),Z3491,(R (R Z5243 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z7305 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2534 113),Z3799,Z5831⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z2912,(R (R Z4250 u20 20) u84 84),(R Z6492 u122 122)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6920 u70 70),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1499 u95 95),(R u63 Z3265 63),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u108 Z609 108),(R (R Z7170 u74 74) u118 118),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u108 Z2223 108),Z3572,(R (R Z5299 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7567,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2623 113),Z3860,(R (R Z6036 u70 70) u82 82)⟩,⟨Z1290,(R u63 Z3025 63),(R Z4578 u100 100),(R (R Z6667 u105 105) u118 118)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z6976 u70 70) u105 105),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u96 Z1538 96),Z3324,Z5178⟩,⟨⟨Z671,(R (R Z7201 u82 82) u122 122),Z671,Z671⟩,Z2300,Z3665,(R Z5334 u86 86)⟩,⟨⟨Z1023,(R (R Z7674 u105 105) u110 110),Z1023,Z1023⟩,(R u49 Z2707 49),Z3978,(R (R Z6140 u74 74) u101 101)⟩,⟨Z1306,(R Z3096 u44 44),(R (R Z4780 u20 20) u84 84),(R Z6728 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6825 u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1398,Z3195,(R (R (R Z4921 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z481 u42 42),(R (R (R Z7045 u74 74) u82 82) u101 101),(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1813 u97 97) u100 100),Z3437,(R (R Z5220 u20 20) u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z7245 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2475 u40 40) u44 44),Z3760,Z5578⟩,⟨(R Z1153 u24 24),Z2859,(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z6272 u105 105)⟩⟩,⟨⟨⟨Z141,(R (R Z6901 u70 70) u82 82),Z141,Z141⟩,Z1479,(R u63 Z3241 63),(R Z5019 u100 100)⟩,⟨⟨(R u79 Z551 79),(R (R Z7114 u74 74) u110 110),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u104 (R u102 Z2058 102) 104),Z3498,(R (R Z5255 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z7351 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u49 Z2545 49),Z3826,Z5872⟩,⟨Z1242,(R u113 Z2956 113),(R Z4294 u86 86),(R Z6580 u105 105)⟩⟩,⟨⟨⟨Z258,(R (R Z6930 u70 70) u118 118),Z258,Z258⟩,Z1507,(R u63 Z3270 63),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z618,(R Z7175 u82 82),Z618,Z618⟩,(R u108 (R u106 Z2269 106) 108),Z3586,(R (R Z5304 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7587 u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2634 113),Z3864,(R (R Z6079 u70 70) u105 105)⟩,⟨Z1294,(R u127 Z3051 127),Z4678,(R (R Z6696 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z6981 u70 70) u122 122),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u63 (R u15 Z1569 15) 63),Z3328,(R (R (R Z5194 u20 20) u84 84) u86 86)⟩,⟨⟨Z691,(R (R Z7219 u82 82) u101 101),Z691,Z691⟩,(R (R Z2345 u101 101) u110 110),Z3680,(R (R Z5380 u86 86) u100 100)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7684 u110 110) u122 122),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R (R Z2750 u101 101) u118 118),Z4002,(R (R Z6164 u74 74) u118 118)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R u108 Z3114 108),(R (R Z4789 u86 86) u100 100),(R Z6736 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6835 u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1421 96),Z3200,(R (R Z4925 u20 20) u84 84)⟩,⟨⟨(R Z485 u42 42),(R Z7056 u74 74),(R Z485 u42 42),(R Z485 u42 42)⟩,Z1828,Z3455,(R (R Z5227 u20 20) u84 84)⟩,⟨⟨(R u79 Z746 79),(R (R Z7264 u82 82) u122 122),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2479 u40 40) u44 44),Z3764,(R Z5670 u100 100)⟩,⟨(R u88 Z1159 88),(R Z2881 u24 24),(R (R Z4206 u20 20) u84 84),(R Z6292 u122 122)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6906 u70 70) u82 82),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1483,(R u127 Z3250 127),Z5047⟩,⟨⟨Z562,(R (R Z7120 u74 74) u101 101),Z562,Z562⟩,(R u104 (R u102 Z2071 102) 104),Z3517,(R (R (R Z5273 u20 20) u84 84) u100 100)⟩,⟨⟨(R u79 Z788 79),(R Z7422 u122 122),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2594,Z3830,Z5968⟩,⟨Z1262,Z2983,Z4390,(R (R Z6616 u101 101) u110 110)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6937 u70 70),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1517,(R u127 (R u96 Z3294 96) 127),Z5110⟩,⟨⟨(R u15 Z634 15),(R Z7189 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u108 Z2275 108),Z3596,(R (R Z5308 u20 20) u84 84)⟩,⟨⟨Z889,(R Z7630 u118 118),Z889,Z889⟩,Z2658,Z3876,(R (R Z6095 u70 70) u118 118)⟩,⟨Z1298,Z3068,Z4718,(R (R Z6711 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7005 u70 70) u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 (R u88 Z1646 88) 96),Z3376,(R (R (R Z5200 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z7227 u82 82),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,Z2364,Z3697,(R Z5471 u100 100)⟩,⟨⟨Z1081,(R (R Z7711 u101 101) u122 122),Z1081,Z1081⟩,(R Z2774 u38 38),Z4038,(R Z6188 u82 82)⟩,⟨Z1366,(R u63 Z3128 63),Z4814,(R Z6749 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14061 ok14061)
