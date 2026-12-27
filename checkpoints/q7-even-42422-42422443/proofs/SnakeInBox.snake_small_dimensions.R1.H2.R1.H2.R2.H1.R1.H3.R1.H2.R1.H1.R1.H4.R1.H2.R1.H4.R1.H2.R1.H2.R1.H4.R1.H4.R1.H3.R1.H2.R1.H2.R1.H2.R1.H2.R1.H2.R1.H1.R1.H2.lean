import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 9298113862040845713436) (lf 96218610196615) (lf 96218610196615)) (node (lf 51133264076883) (lf 860290894061338662) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936101522781798484) (lf 909834881834975268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369129474180055056) (lf 9297996778346138517550) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 136903762043033) (lf 1062958370959122502) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224653501) (lf 8560226102284798001212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013756563) (lf 6420223621556246741008) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 136353267253326) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 972852292208590856) (lf 6778560549) (lf 6778560549)) (lf 3375389)) (node (node (lf 51131384569869) (lf 9150566924451595370512) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519691862294538) (lf 107764957872140) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057823917) (lf 945837291111481364) (lf 132507057823917) (lf 132507057823917)) (lf 3211601))) (node (node (node (lf 1335431) (lf 878307490117713936) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 95668786282536) (lf 7046766629) (lf 7046766629)) (node (lf 64327672045637) (lf 909832139498405930) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1062977062656868388) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 1116999922857476160) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466517) (lf 8855401021365870575662) (lf 1466517) (lf 1466517)) (node (lf 51133398294557) (lf 972891875097378896) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 9002902928456405270596) (lf 2105535) (lf 2105535))) (node (node (lf 10268876933) (lf 7084333429808762830864) (lf 10268876933) (lf 10268876933)) (node (lf 16980091037) (lf 7896161339924160348238) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 516111) (lf 100065759117336) (lf 516111) (lf 516111)) (node (lf 44535523139655) (lf 129755190755340) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 7969840197942238478356) (lf 16175194343) (lf 16175194343)) (lf 3227993))) (node (node (node (lf 4630683653) (lf 878304192388087836) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1080959579624177710) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098997070630109332) (lf 882810542942093372) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712114393) (lf 8560262118987189125158) (lf 16712114393) (lf 16712114393))) (node (node (lf 13892706439) (lf 963886879429279828) (lf 13892706439) (lf 13892706439)) (node (lf 1499305) (lf 119859250413626) (lf 1499305) (lf 1499305)) (node (lf 843877) (lf 1044953867785855064) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 972892974407680082) (lf 17249050865) (lf 17249050865))) (node (node (lf 1253401) (lf 9297978747454954586128) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 74773166129160) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 108856349065228) (lf 132506789388457) (lf 132506789388457)) (lf 3359035)) (node (node (lf 4362346525) (lf 6862945485923151052828) (lf 4362346525) (lf 4362346525)) (node (lf 184723389923344) (lf 936830092729516052) (lf 184723389923344) (lf 184723389923344)) (node (lf 132507192107241) (lf 945837291782946836) (lf 132507192107241) (lf 132507192107241)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 100067102187574) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 16644407416) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108004270019068054) (lf 1044942878508122180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846250171) (lf 9003056040948131495986) (lf 16846250171) (lf 16846250171))) (node (node (lf 114358941237384) (lf 83572547584016) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 8855365002464456196160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 846751500762972168) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 74773166784520) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 936856480001851404) (lf 16040943787) (lf 16040943787)) (lf 3260741)) (node (node (lf 1368227) (lf 9297942725255005323292) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 111057050353700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 1044926379994693668) (lf 7718199347) (lf 7718199347)) (lf 3424633)))) (node (node (node (node (lf 548869) (lf 878285499884830736) (lf 548869) (lf 548869)) (node (lf 8486322024707362447522) (lf 9298275991627431346204) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 909818390569893926) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 1044942872669356068) (lf 16712114389) (lf 16712114389))) (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8855301942174068244526) (lf 1466419) (lf 1466419)) (node (lf 1117012018962530456) (lf 945866978798223434) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1153060609606975676) (lf 945859282015502396) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220629) (lf 783720902826508304) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 131955623329876) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 6936723444023752441864) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 103914386186389) (lf 6420169582758764707864) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893197963) (lf 111063492804620) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 6936723450620822208532) (lf 16980484325) (lf 16980484325)) (lf 3342673))) (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 9297996775047603634216) (lf 15637749927) (lf 15637749927)) (node (lf 119311307530437) (lf 1044940128319766570) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 9002812839971183280166) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 14228414548) (lf 1140973579) (lf 1140973579)) (node (lf 1548437) (lf 105565330604086) (lf 1548437) (lf 1548437)) (node (lf 1567303803656110108) (lf 1044949469739343952) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023663) (lf 9002947964452679057476) (lf 2023663) (lf 2023663))) (node (node (lf 14295474325) (lf 7895990169053459496976) (lf 14295474325) (lf 14295474325)) (node (lf 516155) (lf 8855401038958056620110) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 81366276538380) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 1319055) (lf 8855301930079440338968) (lf 1319055) (lf 1319055)) (node (lf 114912858300615) (lf 81370236092436) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 7453367392674450538516) (lf 16040943791) (lf 16040943791)) (lf 3195229))) (node (node (node (lf 13221666949) (lf 954852741669879836) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 963870387358842934) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 103360469106748) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9002812842170206535722) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 981902377450422358) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953510041) (lf 8043744288718243676218) (lf 12953510041) (lf 12953510041)) (node (lf 942183) (lf 1098997064119607384) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 1098997064119582808) (lf 2105593) (lf 2105593))) (node (node (lf 10330573015638421454856) (lf 7822257235954015617040) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1630403) (lf 860278797419986952) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 6174310412) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522875)) (node (node (lf 10805813393) (lf 783720903631814684) (lf 10805813393) (lf 10805813393)) (node (lf 1712335) (lf 81370236551188) (lf 1712335) (lf 1712335)) (node (lf 132507057856721) (lf 1044916484390486036) (lf 132507057856721) (lf 132507057856721)) (lf 3195245))) (node (node (node (lf 1122313) (lf 116559776604244) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 1080980470345105492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882133) (lf 1098986074036666436) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366109) (lf 7969876248729490063420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 9150269686876188377104) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 8855392024062220468288) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1044909887320064008) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 12550643867) (lf 131951059927056) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504384708614) (lf 1062924286098661384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1098986069003108364) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 1315106069458231330) (lf 9150422815860589019164) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410953392339) (lf 118760074313764) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1098971775351734308) (lf 16443662515) (lf 16443662515)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927612432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 864785697729937448) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 105014501277734) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 1098987168514752548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11476787339) (lf 981886984287633466) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 117659421818926) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 111057050501194) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 9002983988851651575868) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 11543904272) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139100906021037) (lf 131955757547606) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 846764701413228692) (lf 11543969816) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15906463941) (lf 115461539381260) (lf 15906463941) (lf 15906463941)) (node (lf 9298240007368016167084) (lf 9002758786880050085908) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277139))) (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 113260972589096) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 891817741525762098) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515480) (lf 846767995585265702) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 134153036513428) (lf 117659958689846) (lf 134153036513428) (lf 134153036513428)) (node (lf 778319) (lf 972892981051457618) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9002956971651933814852) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 6863008529720864587792) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 8855419056655101018196) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 945837291111350284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211569)) (node (node (lf 1564827) (lf 116558433779736) (lf 1564827) (lf 1564827)) (node (lf 1071971074416656582) (lf 846758100181942292) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8855513644349823500462) (lf 882786896999645204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 1134996726765027356) (lf 4764803079) (lf 4764803079)) (node (lf 15839109290) (lf 12886310976) (lf 15839109290) (lf 15839109290)) (node (lf 103367511432038939215052822) (lf 909834889686761540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 9002857882564526833714) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140957193) (lf 1080983768276009050) (lf 1140957193) (lf 1140957193)) (node (lf 2040001) (lf 113262583201856) (lf 2040001) (lf 2040001)) (node (lf 1925349) (lf 129749620613212) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 10268876937) (lf 105562780467216) (lf 10268876937) (lf 10268876937)) (node (lf 1459221260487139394) (lf 882780300131205128) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 1098976173398310924) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 1319065) (lf 1080958479038808092) (lf 1319065) (lf 1319065)) (node (lf 132505178595473) (lf 105014500835364) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 9003074038853966594068) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 878307492130979886) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583686697) (lf 1135039059036438640) (lf 7583686697) (lf 7583686697)) (node (lf 1549304248486510676) (lf 936857586962661446) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672658419772) (lf 891816086486958140) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3422773267) (lf 6715317483540607893520) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 9298122889031309770816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 666607517815701512) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 12550627467) (lf 8855364976076177129488) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442498) (lf 12818087948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441399517284) (lf 118753430536204) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342663)) (node (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 127556167467044) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 1044932977064558628) (lf 16846315699) (lf 16846315699)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 878301992559493136) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1080958479844114472) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076821) (lf 1098969576328912934) (lf 51133264076821) (lf 51133264076821)) (node (lf 113038991888536552793096246) (lf 1098993765584617508) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 8855364992568851546158) (lf 16308920467) (lf 16308920467)) (node (lf 137453652033690) (lf 1062960569982378058) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138689183988937637950) (lf 8707908141265799938108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108257235091) (lf 1116987275252531216) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980123837) (lf 138553095848026) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 7969840191345168711688) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 778273) (lf 8855220865286147522584) (lf 778273) (lf 778273)) (node (lf 15839396042) (lf 12818546700) (lf 15839396042) (lf 15839396042)) (node (lf 7449960527) (lf 7231970434992514236436) (lf 7449960527) (lf 7449960527)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 963877532842246168) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 864786797510000686) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704738771093) (lf 972882534818578482) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130793) (lf 9002893904764476096550) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (node (lf 12282388647) (lf 7822284280641524072506) (lf 12282388647) (lf 12282388647)) (node (lf 14497218720) (lf 1062964973599031378) (lf 14497218720) (lf 14497218720)) (node (lf 8658034801) (lf 1044942872669552708) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 7822239221555506102288) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 107764958093380) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 91262015537164) (lf 136905372803303) (lf 136905372803303)) (lf 3326259)) (node (node (lf 855771900466610318) (lf 136349643374616) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1071970524325265550) (lf 891794096455729172) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695761) (lf 9002920916466635718676) (lf 62129722695761) (lf 62129722695761)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 3154468903) (lf 13825835086) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 945863680263340100) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 9002947954557074407474) (lf 16980598971) (lf 16980598971))) (node (node (lf 114908697059465) (lf 6420151563962208682000) (lf 114908697059465) (lf 114908697059465)) (node (lf 1116998272919339160) (lf 131954281152576) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1925351) (lf 1099005860212703327) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 14563877001) (lf 8043645186436697161744) (lf 14563877001) (lf 14563877001)) (node (lf 11953940565910645915652) (lf 909801897895477256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 103360267517964) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 303139) (lf 95667980976156) (lf 303139) (lf 303139)) (node (lf 16174948497) (lf 107758515421220) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 882796790993436708) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 92918464454789) (lf 1080971124630487086) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362412049) (lf 8855256906177794457646) (lf 4362412049) (lf 4362412049)) (node (lf 136903762043093) (lf 108858027245638) (lf 136903762043093) (lf 136903762043093)) (node (lf 139105067245757) (lf 8560199080687033729084) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013707411) (lf 7822122127965194256400) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 116562057658446) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 801715503818375176) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 15944730714125) (lf 8855391997673941401616) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 93464864047116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873069) (lf 765693303332306964) (lf 132507057873069) (lf 132507057873069)) (lf 3260747)) (node (node (lf 88859811120685952419553314) (lf 131951865233436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929188018558074372242) (lf 134153237332004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 972880879511109668) (lf 68727597867123) (lf 68727597867123)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 1597475) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 8043744272225569259548) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933972369477) (lf 882810541465698342) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 945863679390810148) (lf 16980549875) (lf 16980549875))) (node (node (lf 756688309476966532) (lf 954870335600754742) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155863667130408) (lf 105564793733166) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16711885013) (lf 1098987168514957382) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 8707800054874742849596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161240211) (lf 7084306408210998558736) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064114716) (lf 138552290541646) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906709733) (lf 74772964999176) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233317385788735498) (lf 107758515421196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 81370034765844) (lf 16980517101) (lf 16980517101)) (lf 3244369))) (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 8855220874082240544808) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995510293) (lf 936853737262678058) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 1099005860212703268) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 1135012670153392192) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2007219) (lf 9150666020136072118318) (lf 2007219) (lf 2007219)) (node (lf 68725718605853) (lf 114362027835472) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 7969903274725300846660) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235077) (lf 95667175669776) (lf 117108257235077) (lf 117108257235077)) (node (lf 139100905906333) (lf 8043735292514105196622) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 882780299929878536) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 86441664369572614215221262) (lf 7084387477402337886232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197523471) (lf 129749620613132) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194319) (lf 846758099980615700) (lf 16175194319) (lf 16175194319)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 1135002775152721966) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9002984002601856041108) (lf 882808887433527356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018089) (lf 1044926379995136038) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892968591) (lf 963886881576763476) (lf 13892968591) (lf 13892968591)) (node (lf 1499289) (lf 131953878499386) (lf 1499289) (lf 1499289)) (node (lf 876645) (lf 1062968272133914712) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 9002984000946279481426) (lf 2105597) (lf 2105597))) (node (node (lf 48929945329673) (lf 7084387473004291375120) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 666607518017028104) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 111055640756236) (lf 136905372803241) (lf 136905372803241)) (lf 3391803)) (node (node (lf 2214797329) (lf 7084306414808068325404) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052884099088) (lf 945837291984273428) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107217) (lf 9002956945263654748180) (lf 132507192107217) (lf 132507192107217)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 105564660326464) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 16912842876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108004270018969750) (lf 1044942872669577284) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846119099) (lf 9003074055346641010738) (lf 16846119099) (lf 16846119099))) (node (node (lf 114359947894926) (lf 7600743184681767469072) (lf 114359947894926) (lf 114359947894926)) (node (lf 103916399648939) (lf 9150512907644345892928) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 882780298318807048) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 6107389979) (lf 116557896908816) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 1044940126038065160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 945863679390810124) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 1400995) (lf 102265050841116) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 114362027737124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 1062940778772611108) (lf 16577896691) (lf 16577896691)) (lf 3449251)))) (node (node (node (node (lf 90119) (lf 878287698908119056) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 783720904437121064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 936853736994242598) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 1062957271447273508) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 13087752250) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 9150449847353957941294) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 972888583004946506) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910140) (lf 972880879779774524) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 46730922074131) (lf 819749699845537808) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107373) (lf 136353669906516) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 7231871349203642138632) (lf 15906676933) (lf 15906676933)) (lf 3408159)) (node (node (lf 103914654638229) (lf 7084252369413516525592) (lf 103914654638229) (lf 103914654638229)) (node (lf 8634058124478159274122) (lf 111057050353676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590573) (lf 7231871355800711905300) (lf 139104127590573) (lf 139104127590573)) (lf 3162451))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 105564391079976) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704738771155) (lf 1062954526829281322) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150697582724241866934) (lf 7231970444888118886438) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973575) (lf 14228676692) (lf 1140973575) (lf 1140973575)) (node (lf 2007229) (lf 8855301946572114755638) (lf 2007229) (lf 2007229)) (node (lf 1567320846287716380) (lf 1062963874087403600) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2023615) (lf 7969939303522319876164) (lf 2023615) (lf 2023615))) (node (node (lf 14295408773) (lf 8855220860888101011472) (lf 14295408773) (lf 14295408773)) (node (lf 516151) (lf 9150548944137946316878) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 846758097832804364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 1564833) (lf 9150449835259330035736) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 860278798225293332) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 107762072748165) (lf 963859940924637212) (lf 107762072748165) (lf 107762072748165)) (node (lf 130304812884139) (lf 1080963977670688822) (lf 130304812884139) (lf 130304812884139)) (node (lf 48934106587207) (lf 1044938474623066172) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 7305793452179133595690) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973581) (lf 981902379597906006) (lf 1140973581) (lf 1140973581)) (node (lf 16711688375) (lf 8855419042361449857082) (lf 16711688375) (lf 16711688375)) (node (lf 942187) (lf 127556167467100) (lf 942187) (lf 942187)) (lf 2105585)) (node (node (lf 84122774184073) (lf 7896044212248988041232) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 860280996443275272) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 127550328438796) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277117)) (node (node (lf 12953329821) (lf 864785696924631068) (lf 12953329821) (lf 12953329821)) (node (lf 16174948559) (lf 1044916484390510612) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347153) (lf 1062930883168403476) (lf 141303419347153) (lf 141303419347153)) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 117659288232022) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 1080981569856733270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603545) (lf 1098986069003329604) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329366077) (lf 882808887232200764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1543675923) (lf 9297843639466133225488) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 9298113881832055013440) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 666607514057605128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 14698127515) (lf 136349106503696) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 1098953083654496264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 972891874627551244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227975)) (node (node (lf 10773348921001831055364) (lf 105563585773596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092925651) (lf 118753631862820) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 846774590507466788) (lf 16577880275) (lf 16577880275)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 783715955024183312) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 11544100904) (lf 2751782949) (lf 2751782949)) (node (lf 64327135158293) (lf 91265841201190) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 1044946171204288548) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 1080966176089964602) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 131953073193006) (lf 16308953267) (lf 16308953267)) (node (lf 138003407790235) (lf 1044946177043005514) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 1044938474623041596) (lf 1007735) (lf 1007735))) (node (node (lf 10182981044251920580612) (lf 954857688666898448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100906021021) (lf 136353804124246) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 9002812823478508863496) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 103364831715482) (lf 1080958478770372632) (lf 103364831715482) (lf 103364831715482)) (node (lf 15906513093) (lf 115455096930316) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 6936741465019331723284) (lf 1957999) (lf 1957999)) (lf 3342675))) (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 131952670539816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704470319253) (lf 909832140035276850) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417176) (lf 8560136018197622521894) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 131953610063926) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248755921) (lf 972892974609006674) (lf 17248755921) (lf 17248755921)) (node (lf 8658067577) (lf 972885277826285636) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 7084369458605781860368) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 9298239993616737894484) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 972858889278226444) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244337)) (node (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 936862535504150670) (lf 882810540257738772) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 94569275613224) (lf 4764852231) (lf 4764852231)) (node (lf 129754989961386) (lf 954868685662224448) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441748167) (lf 909834883244310596) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 9002893911361545863218) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 1135039058432458864) (lf 44531361882121) (lf 44531361882121)) (node (lf 1384601) (lf 116561118134336) (lf 1384601) (lf 1384601)) (node (lf 1990885) (lf 134148203995228) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 119307280490633) (lf 7600923328666862616592) (lf 119307280490633) (lf 119307280490633)) (node (lf 1459212463387459588) (lf 891817738707189768) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742795) (lf 882808885621522444) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 12953329809) (lf 6715398554930970476572) (lf 12953329809) (lf 12953329809)) (node (lf 1974481) (lf 105014769303588) (lf 1974481) (lf 1974481)) (node (lf 1153054011731837136) (lf 765703198936973348) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 11678277678) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461201) (lf 1135043457082949752) (lf 4362461201) (lf 4362461201)) (node (lf 1549287205854937112) (lf 936857580520210502) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 114852675792889672658288700) (lf 7674755365147364638780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 6862891436130552741904) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 9150666030031676768320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 8559955857719852957704) (lf 7047258181) (lf 7047258181)) (lf 3227925)) (node (node (lf 14698373275) (lf 9150512881256066826256) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 6375637004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868452) (lf 127550328897548) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162443)) (node (node (lf 30239724216359) (lf 113260167282716) (lf 30239724216359) (lf 30239724216359)) (node (lf 133604958691475) (lf 127550328922148) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 1098976173398310948) (lf 16309182643) (lf 16309182643)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 837759150552727568) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 1135001675372658728) (lf 7046766631) (lf 7046766631)) (node (lf 64327403610181) (lf 882810541734133802) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 1044953867785797668) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 13087801408) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 9150512897748741242926) (lf 133603213598867) (lf 133603213598867)) (node (lf 137453651968154) (lf 1098989372571549770) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105595) (lf 9003056046445689634876) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 1135001673762045968) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472861) (lf 136355548954736) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 846751502910849032) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 221207) (lf 9150368770466037219352) (lf 221207) (lf 221207)) (node (lf 15839346884) (lf 6376095756) (lf 15839346884) (lf 15839346884)) (node (lf 7449927759) (lf 7305757411287486660628) (lf 7449927759) (lf 7449927759)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 11678351406) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470204565) (lf 105015306584114) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283609) (lf 7674737338654227218470) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 954876383787122766) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 8855301948771138011194) (lf 12282290327) (lf 12282290327)) (node (lf 17181638816) (lf 1062964968028889170) (lf 17181638816) (lf 17181638816)) (node (lf 8658034753) (lf 1098986069003305028) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 7896026197850478526480) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151776) (lf 127556167467103) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 93461307228172) (lf 132506789404841) (lf 132506789404841)) (lf 3359031)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 909832138022010900) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 936830092528189460) (lf 7584194665) (lf 7584194665)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 14228488276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415255) (lf 972885278027612228) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315739) (lf 9002956961756329164850) (lf 16846315739) (lf 16846315739))) (node (node (lf 114909770817673) (lf 6715299469142098378768) (lf 114909770817673) (lf 114909770817673)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1099008059235991647) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 8855301925681393827856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14295801989) (lf 936853734980976648) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 1044938474622779404) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 319523) (lf 8043564128240474112028) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 108864469516324) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 909818389160312868) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 1116999921649516590) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583834153) (lf 9297978763947629002798) (lf 7583834153) (lf 7583834153)) (node (lf 119311441764505) (lf 1044943978019749958) (lf 119311441764505) (lf 119311441764505)) (node (lf 139105067180221) (lf 7748569363040101335100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161191059) (lf 8855139796094808195088) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 117661569302606) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 846751500763168776) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 33537050976269) (lf 9298113855443775946768) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519692063694914) (lf 105015306240012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 846758097832935444) (lf 16980484331) (lf 16980484331)) (lf 3342667)) (node (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206032956583854226) (lf 134148203995172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 103360267517988) (lf 68727597867093) (lf 68727597867093)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 116561319460899) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 8855419025868775440412) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610195) (lf 882796792805621798) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662549) (lf 972885277557686308) (lf 16443662549) (lf 16443662549))) (node (node (lf 756688309946753158) (lf 981891933365026870) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369155862459121680) (lf 7822284274044454305838) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 14564368537) (lf 936859785985917002) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975724) (lf 9002947960054632546364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 117661971955796) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 1044909887320260616) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 9298239956233342550032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 108864469516300) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091565) (lf 1044916484390027284) (lf 139104396091565) (lf 139104396091565)) (lf 3260753))) (node (node (node (lf 1204363) (lf 13087408144) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 7084387486198430908456) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045589) (lf 936842187357421610) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1099008059235991588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 1135014321366990912) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443220147) (lf 9298239972726016966702) (lf 16443220147) (lf 16443220147)) (node (lf 68725718556701) (lf 114355585384528) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 909834883042984004) (lf 2056431) (lf 2056431))) (node (node (lf 14295441557) (lf 7600842263873569800208) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 9298113889528636407886) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 7969930263337716285448) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 1319067) (lf 105563317338136) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 134148203995148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 8560136008302017871892) (lf 16175194287) (lf 16175194287)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 864791195556511798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098995421161226388) (lf 936852082962071612) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712016089) (lf 8707908129171172032550) (lf 16712016089) (lf 16712016089))) (node (node (lf 7600842263877932630150) (lf 1080980469741125716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2039991) (lf 138550948364346) (lf 2039991) (lf 2039991)) (node (lf 942181) (lf 1062968266563772504) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 1098993765584699474) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330320810210796666888) (lf 102264245534736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 680003) (lf 105012487553032) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 114354578292748) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440955)) (node (node (lf 4362346521) (lf 92369446043676) (lf 4362346521) (lf 4362346521)) (node (lf 1513271052884099088) (lf 972882532805312532) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192074449) (lf 972858889547218964) (lf 132507192074449) (lf 132507192074449)) (lf 3342697))) (node (node (node (lf 13355901063) (lf 1409187) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1080977171810222158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108003719927611542) (lf 1062957277017636932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298289549712696230074) (lf 7305793462074738245692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936836693155233928) (lf 8043465042451602014224) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 9298086860234290741312) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 972852292208394248) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 10537361555) (lf 117657408552976) (lf 10537361555) (lf 10537361555)) (node (lf 12027664488512300269574) (lf 1044909887320743944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 972885277557686284) (lf 16846250155) (lf 16846250155)) (lf 3342661)) (node (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 114355585286180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 1098969576328445988) (lf 16846332147) (lf 16846332147)) (lf 3506553)))) (node (node (node (node (lf 155655) (lf 756694357259911184) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 819749701456150568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 945860936248999974) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 1098986069003108388) (lf 16980549845) (lf 16980549845))) (node (node (lf 5033271307) (lf 927848738104918074) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 9298023799943902789678) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 972888576562495562) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 8560262131081817030716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15944596496389) (lf 837764098355052560) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107357) (lf 138552693194836) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 7969741112153366380552) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 846764701413228692) (lf 92369177608216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14027415749) (lf 114362027737100) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 7748380189865518874644) (lf 15906676909) (lf 15906676909)) (lf 3195219))) (node (node (node (lf 7158066364012550996100) (lf 1134996725959720976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 8855301938875533361192) (lf 15637749897) (lf 15637749897)) (node (lf 119311307530389) (lf 1062942977796333610) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7305757421183091310630) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 2007189) (lf 9298023804341949300790) (lf 2007189) (lf 2007189)) (node (lf 778331) (lf 1062963868517261392) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 945863680062013508) (lf 1958079) (lf 1958079))) (node (node (lf 7822122132367603810436) (lf 9150368766067990708240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516143) (lf 9298122896727891165262) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 882786895388639244) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 1269911) (lf 9298023787849274884120) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 747678908379611156) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 12617883818) (lf 12483657786) (lf 12617883818) (lf 12617883818)) (node (lf 65426780905495) (lf 891820491177246788) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 7231970451485188653106) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973577) (lf 1080981569252753494) (lf 1140973577) (lf 1140973577)) (node (lf 1581225) (lf 9298239979323086733370) (lf 1581225) (lf 1581225)) (node (lf 106994141370981130044981282) (lf 127550328922204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248952513)) (node (node (lf 10268893321) (lf 9150422809263519252496) (lf 10268893321) (lf 10268893321)) (node (lf 1728707) (lf 860285394489851912) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465768) (lf 1044926379994693644) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3350935)) (node (node (lf 1319069) (lf 11544002588) (lf 1319069) (lf 1319069)) (node (lf 14027448465) (lf 1062954525352886292) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314385) (lf 1098959680724238356) (lf 141303419314385) (lf 141303419314385)) (lf 3260781))) (node (node (node (lf 79790579942186610048679940) (lf 119858311487578) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362461225) (lf 1080983768879988826) (lf 4362461225) (lf 4362461225)) (node (lf 66526426882073) (lf 909835989198389318) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 8560172059089269456956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 774704907478597648) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 8043744292016778559552) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 6936642379230459625480) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 105013292728332) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 114355383959564) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260743)) (node (node (lf 10773348921001831055364) (lf 7822284264148849655836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211795902611) (lf 6174531620) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 891810587452260388) (lf 16577880243) (lf 16577880243)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 878297594512916496) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 954857690277511208) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076869) (lf 1062954526560845862) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 1098989367538040868) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 1135009371618508858) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 136351119769646) (lf 12550824083) (lf 12550824083)) (node (lf 137453652033738) (lf 1044946171204460618) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007711) (lf 1062952873400959036) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 963864887921655824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 131956025983066) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 7231970428395444469768) (lf 7986798663) (lf 7986798663)) (lf 3195173)) (node (node (lf 103364630364308) (lf 7084333434206809341976) (lf 103364630364308) (lf 103364630364308)) (node (lf 13960298692) (lf 118760074313740) (lf 13960298692) (lf 13960298692)) (node (lf 7584211023) (lf 9002776801278559600660) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 954870333587488792) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 8855392010868080934952) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704738771141) (lf 936853737799548978) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 7748515307749944885286) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544503578646) (lf 9298239977124063477814) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564335777) (lf 115455097012306) (lf 14564335777) (lf 14564335777)) (node (lf 8658067569) (lf 8560262135479863541828) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 100065222246416) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 9150566962934502342742) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 1062930883167813644) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162419)) (node (node (lf 1564823) (lf 119856968712216) (lf 1564823) (lf 1564823)) (node (lf 1071971074416656526) (lf 882786897200971796) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211049) (lf 9002893894868871446548) (lf 7584211049) (lf 7584211049)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 878297596123529256) (lf 4765048839) (lf 4765048839)) (node (lf 15839232173) (lf 1080969475228827712) (lf 15839232173) (lf 15839232173)) (node (lf 135804250415315) (lf 936856487451033668) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 9002902918560800620594) (lf 16980599019) (lf 16980599019))) (node (node (lf 5435957261) (lf 5756068777307456864272) (lf 5435957261) (lf 5435957261)) (node (lf 2039977) (lf 117660629778496) (lf 2039977) (lf 2039977)) (node (lf 1876163) (lf 1062977068226936936) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 14563877013) (lf 7822284257551779889168) (lf 14563877013) (lf 14563877013)) (node (lf 1459221259480481796) (lf 891787499385962504) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 936852081955274764) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 1319057) (lf 6862972507520915324956) (lf 1319057) (lf 1319057)) (node (lf 1712273) (lf 105015306240036) (lf 1712273) (lf 1712273)) (node (lf 1153054011731804368) (lf 801731996492808228) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3178869))) (node (node (node (lf 92919001325703) (lf 13087653934) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834159) (lf 6863008546213539004462) (lf 7583834159) (lf 7583834159)) (node (lf 12691900403601495457816) (lf 945864779774967878) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 114852675792889672121417788) (lf 7969903270327254335548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 7084252365015470014480) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 9298239982621621616704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 9298086833846011674640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 105014500835340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 129749620588556) (lf 139104396091627) (lf 139104396091627)) (lf 3195211)) (node (node (lf 56628540137479) (lf 116558702215196) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361377491) (lf 129755190755364) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 882808885621522468) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 878304191582781456) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 6862972514117985091624) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 882798991828877354) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 127550328897572) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 963875884313002048) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 9298086850338686091310) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020317460381850) (lf 1098989367538212938) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105591) (lf 7969885260326791331908) (lf 2105591) (lf 2105591))) (node (node (lf 14295408787) (lf 6715398548333900709904) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 138554572243056) (lf 12684992669) (lf 12684992669)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 221199) (lf 9297942723055982067736) (lf 221199) (lf 221199)) (node (lf 15839396036) (lf 127556167467020) (lf 15839396036) (lf 15839396036)) (node (lf 7449731119) (lf 7453331363877431509012) (lf 7449731119) (lf 7449731119)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 878301993364799516) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 954858790057574446) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098997070630109380) (lf 1062954527366152242) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238745) (lf 8560199068592405823526) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706443) (lf 963883580894396494) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181573280) (lf 118760074346584) (lf 17181573280) (lf 17181573280)) (node (lf 8657969217) (lf 8707908145663846449220) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 8855256889685120040976) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 129755190755423) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 103358119837708) (lf 136904835915945) (lf 136904835915945)) (lf 3424567)) (node (node (lf 2214830105) (lf 9298239960631389061144) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 909808494965243924) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 9002947938064399990804) (lf 7584194641) (lf 7584194641)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 14362706006) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108004270019068102) (lf 107764958068804) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315707) (lf 9002983983354093436978) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170760) (lf 6862873421732043227152) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 666607512983797768) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 936823495659749384) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 1062952873400696844) (lf 15906726091) (lf 15906726091)) (lf 3195205)) (node (node (lf 352291) (lf 8855220867485170778140) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 108858027065380) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 972868784883023908) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 837769597188259894) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583637521) (lf 7822257252446690033710) (lf 7583637521) (lf 7583637521)) (node (lf 16711885015) (lf 1044943972181205062) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 7969930291925018607676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 9150287701274697891856) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 119860592590926) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 882780298319003656) (lf 7852564549) (lf 7852564549)) (lf 3424537)) (node (node (lf 51129237020685) (lf 8855401004873196158992) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175256455500754599946) (lf 97862910623756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 882786895388770324) (lf 15906726061) (lf 15906726061)) (lf 3490127)) (node (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 860280998456541222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 1044938474622779428) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 734170311808974864) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 9298239962830412316700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933972369429) (lf 909832139229970470) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 107758314094628) (lf 16980582645) (lf 16980582645))) (node (node (lf 756688309946753156) (lf 1080963977066709046) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1369155863667081232) (lf 7896071250339426730030) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 16711884953) (lf 936859779543466058) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 7969939299124273365052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7748434236364146507923) (lf 8855193839290336739344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187757) (lf 119860995244116) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241477) (lf 1098953083654012936) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 9298275985030361579536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772278987) (lf 108858027065356) (lf 15772278987) (lf 15772278987)) (node (lf 16175177901) (lf 1098959680723779604) (lf 16175177901) (lf 16175177901)) (lf 3293521))) (node (node (node (lf 1597579) (lf 954870333050617872) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 102265856147496) (lf 11342766217) (lf 11342766217)) (node (lf 64327135043605) (lf 972882534281707562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7231889380094826070054) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 16443138197) (lf 9298276001523035996206) (lf 16443138197) (lf 16443138197)) (node (lf 1567320846287716436) (lf 1044949475577888848) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056383) (lf 7748569367438147846212) (lf 2056383) (lf 2056383))) (node (node (lf 10537312389) (lf 7822203192758487072784) (lf 10537312389) (lf 10537312389)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1044909887320719368) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 1319063) (lf 7600923333064909127704) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 105013292859412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 8707709960891962720276) (lf 16040943823) (lf 16040943823)) (lf 3178845))) (node (node (node (lf 13221568645) (lf 927848736091652124) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 12215222326) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098997070629994644) (lf 972882535489667132) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445854497302812360920) (lf 9003056034351061729318) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 1080980471888609364) (lf 1187857) (lf 1187857)) (node (lf 12953510057) (lf 9298113878533520130106) (lf 12953510057) (lf 12953510057)) (node (lf 876647) (lf 1098997069152944216) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 9003056058540317540434) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573015638421454868) (lf 7600896307069098344464) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1614019) (lf 74773166325768) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 118753161674764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491)) (node (node (lf 4362346513) (lf 9297915703657241051164) (lf 4362346513) (lf 4362346513)) (node (lf 184725470322704) (lf 972858889748545556) (lf 184725470322704) (lf 184725470322704)) (node (lf 141303419347177) (lf 9002983966861419020308) (lf 141303419347177) (lf 141303419347177)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1597612) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 981901278542774356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 1062957271447494724) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7748515319844572790844) (lf 2072701) (lf 2072701))) (node (node (lf 114359947894920) (lf 8855121781696298680336) (lf 114359947894920) (lf 114359947894920)) (node (lf 103916399583387) (lf 8043735284817523802176) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 74772964802568) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 10537361547) (lf 119856431841296) (lf 10537361547) (lf 10537361547)) (node (lf 12027736546106338197510) (lf 1062954524547579912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 107758314094604) (lf 15772246187) (lf 15772246187)) (lf 3162439)) (node (node (lf 1315073083908046852) (lf 8855274910680699322396) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438020455122562727954) (lf 115455096930340) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 882798990016725028) (lf 16443662547) (lf 16443662547)) (lf 3539321)))) (node (node (node (node (lf 155659) (lf 94568939913232) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 837764099965665320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 972882534013272102) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 108857825738788) (lf 16443547861) (lf 16443547861))) (node (node (lf 5033517067) (lf 954865386523361338) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 116559910174766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 111063492952138) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204256956) (lf 8707836083671761879100) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 46731190542357) (lf 864785696119324688) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 747672311108517896) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 87971467575444) (lf 864785696656195608) (lf 87971467575444) (lf 87971467575444)) (node (lf 15906513099) (lf 114355585286156) (lf 15906513099) (lf 15906513099)) (node (lf 16980484269) (lf 8560036929110215540756) (lf 16980484269) (lf 16980484269)) (lf 3227987))) (node (node (node (lf 1089541) (lf 1135014318145765392) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 9298023796645367906344) (lf 127554691580040) (lf 127554691580040)) (node (lf 134704470319301) (lf 882810542271004722) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 7969840207837843128358) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (node (lf 16443220117) (lf 116560447045686) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 1098992666073096272) (lf 778327) (lf 778327)) (node (lf 1153058960071049406) (lf 8560235113882099269700) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1677910035) (lf 9297942718657935556624) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 8043744303011894837332) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 936830091722391564) (lf 66528037642281) (lf 66528037642281)) (lf 3178801)) (node (node (lf 1269903) (lf 113259898847256) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 801722103908155412) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7969876226739257507860) (lf 16040714415) (lf 16040714415)) (lf 3293533))) (node (node (node (lf 2617319431) (lf 981874339434151964) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961386) (lf 1080966176693944378) (lf 129754989961386) (lf 129754989961386)) (node (lf 103367511432038939215151126) (lf 891820484734795844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266907) (lf 846774592655032370) (lf 8255266907) (lf 8255266907))) (node (node (lf 5435957263) (lf 1117010368419266646) (lf 5435957263) (lf 5435957263)) (node (lf 1581209) (lf 9298276008120105762874) (lf 1581209) (lf 1581209)) (node (lf 1892581) (lf 129755190755420) (lf 1892581) (lf 1892581)) (lf 2105537)) (node (node (lf 88520954912905) (lf 9297996761853464100880) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 882810539452432392) (lf 1613893) (lf 1613893)) (node (lf 1117024664621449384) (lf 882798990016725004) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375425)) (node (node (lf 10805780625) (lf 981879287236476956) (lf 10805780625) (lf 10805780625)) (node (lf 14027448465) (lf 1062930883168428052) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837160) (lf 9003056024455457079316) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 138550009159804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452497) (lf 1117024660526923888) (lf 3154452497) (lf 3154452497)) (node (lf 66526426865689) (lf 909835982755938374) (lf 66526426865689) (lf 66526426865689)) (node (lf 68726792364093) (lf 9002893916859104002108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 6420169578360718196752) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 8855401031261475225664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 7231790284410349322248) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 14698111123) (lf 7896134284241535614992) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 81370235961356) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868458) (lf 1098993765584617484) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293511)) (node (node (lf 1315106069256880132) (lf 8855301932278463594524) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361361107) (lf 6376095780) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 97862709297188) (lf 16846315731) (lf 16846315731)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 819744752043212816) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 963864889532268584) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672078421) (lf 1098983323579875366) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 115454895603748) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 138550143057966) (lf 16308986035) (lf 16308986035)) (node (lf 120410617757850) (lf 1062960575552520266) (lf 120410617757850) (lf 120410617757850)) (node (lf 974943) (lf 1098981670956793916) (lf 974943) (lf 974943))) (node (node (lf 10268876947) (lf 1080958478233501712) (lf 10268876947) (lf 10268876947)) (node (lf 12953559197) (lf 136354072559706) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 7674692286165279014920) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 103364831715476) (lf 95667712540696) (lf 103364831715476) (lf 103364831715476)) (node (lf 129756332376260) (lf 118753631862796) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210991) (lf 9002812830075578630164) (lf 7584210991) (lf 7584210991)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 963859940656201752) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664843) (lf 837765199745728558) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311307415701) (lf 936846585403932722) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 8560172046994641551398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503480342) (lf 105565599039546) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17181638864) (lf 1044950569250971730) (lf 17181638864) (lf 17181638864)) (node (lf 8658067521) (lf 9002983993249698086980) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 7600878292670588829712) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 9298140915524447191126) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 1098959680723648524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195187)) (node (node (lf 1564815) (lf 131951596797976) (lf 1564815) (lf 1564815)) (node (lf 1071971074416623758) (lf 891817739512496148) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 70926084186217) (lf 9002902902068126203924) (lf 70926084186217) (lf 70926084186217)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 878307491728326696) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1116998272247857216) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 936856481008582724) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 9002920932959310135346) (lf 16980599003) (lf 16980599003))) (node (node (lf 5435957257) (lf 774702708455309328) (lf 5435957257) (lf 5435957257)) (node (lf 2039961) (lf 119859653066816) (lf 2039961) (lf 2039961)) (node (lf 1876131) (lf 1062977062656868447) (lf 1876131) (lf 1876131)) (lf 3252619)) (node (node (lf 10805780617) (lf 7896071233846752313360) (lf 10805780617) (lf 10805780617)) (node (lf 11953940565910645915652) (lf 909832137216704520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 972880879511109644) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 1581217) (lf 7084333436405832597532) (lf 1581217) (lf 1581217)) (node (lf 16174948497) (lf 107764957872164) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597586640) (lf 846767993437601828) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3195253))) (node (node (node (lf 84122371432581) (lf 954870335063883822) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583686673) (lf 7084369475098456277038) (lf 7583686673) (lf 7583686673)) (node (lf 14564384981) (lf 108864469696582) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 909830484996472892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 9298276011418640646208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 747672307484622856) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 1286173) (lf 8043735258429244735504) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 105014769303564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 747678904554389524) (lf 16175177963) (lf 16175177963)) (lf 3244363)) (node (node (lf 88858040197222780681601030) (lf 119857237147676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043744303020015894674) (lf 129749620613156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 936852081955274788) (lf 2007157) (lf 2007157)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 864780748316999696) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 7084333443002902364200) (lf 2751766537) (lf 2751766537)) (node (lf 64327403610133) (lf 891817740988891178) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 134148203970596) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 1080971125838446656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1548467) (lf 8855392014166615818286) (lf 1548467) (lf 1548467)) (node (lf 68725718605909) (lf 945870277333106768) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 891820484533469252) (lf 2105583) (lf 2105583))) (node (node (lf 10537345173) (lf 6862972500923845558288) (lf 10537345173) (lf 10537345173)) (node (lf 16980091053) (lf 138555109113976) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 7674728314962298044424) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 778263) (lf 7084369463003828371480) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 127550328922124) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 7674692292762348781588) (lf 16175194347) (lf 16175194347)) (lf 3211609))) (node (node (node (lf 2483200005) (lf 837759151358033948) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 963865989312331822) (lf 102816082649227) (lf 102816082649227)) (node (lf 972894631594852500) (lf 1098983324385181746) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712114409) (lf 9002956955159259398182) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222791) (lf 963883583041880142) (lf 11745222791) (lf 11745222791)) (node (lf 1581239) (lf 9298023806540972556346) (lf 1581239) (lf 1581239)) (node (lf 140751985574048) (lf 118753631895640) (lf 140751985574048) (lf 140751985574048)) (node (lf 17249050873) (lf 9003056050843736145988) (lf 17249050873) (lf 17249050873))) (node (node (lf 7896026202252887867526) (lf 9150404794865009737744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 105012487356424) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 107756703219724) (lf 136905372803301) (lf 136905372803301)) (lf 3506487)) (node (node (lf 2214830097) (lf 774711505353768988) (lf 2214830097) (lf 2214830097)) (node (lf 184725470322766) (lf 936853735786283028) (lf 184725470322766) (lf 184725470322766)) (node (lf 7584161873) (lf 7969939277134040809492) (lf 7584161873) (lf 7584161873)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 95669055676462) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 16107536496) (lf 131403384971431) (lf 131403384971431)) (node (lf 972895731106496662) (lf 107758515617860) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846250203) (lf 1098976173398655026) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155233928) (lf 7084234350616960499728) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 7896134310629814681664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 74769206706184) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 3959660571) (lf 9298023783451228373008) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 972852292678778888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 909834881834975244) (lf 15906726059) (lf 15906726059)) (lf 3227973)) (node (node (lf 417827) (lf 9150368772665060474908) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 111063492804644) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 91265639432228) (lf 7986896947) (lf 7986896947)) (lf 3342711))) (node (node (node (lf 684626317392527492) (lf 12215148598) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583834129) (lf 7896044228741662457902) (lf 7583834129) (lf 7583834129)) (node (lf 14564384921) (lf 1062958376529264710) (lf 14564384921) (lf 14564384921)) (node (lf 141304224719037) (lf 936852082760745020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161207443) (lf 774711504548462608) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 936823494652755976) (lf 7852564517) (lf 7852564517)) (lf 3490073)) (node (node (lf 51131384569877) (lf 9298122862643030704144) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 103360468844556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 909808493555646484) (lf 16175177957) (lf 16175177957)) (lf 3178833)) (node (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1744981) (lf 860285396503117862) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 1098981670956531748) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p22740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb23ccc7e30f311f663f887ee8f4b1fc43d247438fe21d0a3dcc7f90f711b763fc86dc8f2b1fe43ca47418ff21d0239dc7f90e751f4e3e987d88f5b1f4c3d647a38fa61e8a3a5c7d30e951eae3ee87aa8f071f743c147778fba1dda399c7dd0e651bae3ee86ea8f3f1fac3cf47818fd61e02398c7eb0e611c463f487108da31fa4368478b8fd21e2a34cc8010d311f7e3fd86988f7b1ffc34c47bb8ffa1a623dcc7f70d3118663ef8618899b1eec26647b78f721332388c7b709991c3e3de84cc83471c3c0d1470d8e22068a384c70d03451b7638481a280231b7400846db8db60042368c6d100210b7e19482de85c30ca4170448d895a1232227c4af089d11462578450874f12c41d3437d86860df21c0c34307010dee1a1837a87cf0d141f34ecb883a3b2a178c33105e10d7e1a3835e9ef707847bd4f7786623dda7bec34d1ef93ce62948f389f3f074c7a84f3f8be63cfa782c33f1e093e7627d8f129f37073425d4f1780ba3c5a795c3411e5515ce19a85729dcb141c7724265866a0992135c33504d509060f18240848b078c122424383c6090a1c5c34b07150af619982bc85ef0cc417b42ef86620bba106c1e1041908260f08208841f0784107424783c6091a1fec34d07f90fde1a683f6840f0784103437786920dda14ec1e5053909260f1824886f30d241bc437586920dd21b8c34906e10dce1a4837287f70d341fd4f6d83c63db218dc1cb06350aee0f082ba8dfb1f8c37e470b8e16068a7ccc04106ad1cf63f1873c9f2f16942e74f95846a0bba7c1c5ff06ae1d8c3ed4e3f81da3e0a6c5cd8b1c7d3e4e0f286590ca60a727c8c0bf017600b21abc33f06ad38d626e8023041536366c68405083e106c6d64d8d9b1a104c2078dae9b1b36fc2138eaa9b17362c6c684271c69362e209840f1b153e3e19a80b70ae53e360e082fb1f17057c0c24ead88263ab2757c42708263aba70bc5030a951c1e3ac87069c0f058c32883dd09190bc632c82f099e7385c7018d7d081a381a1afc04706bd33c628f854a99d316842cf84ea8fc31f8c3f04ce79a3a33a40bd8cf299bb3e2c673817f03023372673ccf102f6339a7c5cced19c205f468d4f899b6a3adc2038eb09f0f373475d84111d893e1634e86a30d093e0e19f804102263d641ab4f8182ce06327bfc62508c538fe6c88e3f082238e2179c33105e51cae3a6872a9efb03ec1fd4f7b80b60832293c5270a461aba7bcc23505e10a360ef828c951709dc54543f9869a03ec1fc4f778cb20bca70bce171b0210246c14e178846104470b4f75869a0fe2371c7b30dc53dce1a4851d06e93dc60f0851f04110bd619882f49edf05a40c94f6d8ace02641234269866a09a27b5c4f30a6d3da6480890304ea241a7b3c2651ecb16b42d484ea86a70cfc1a94f6388da2a5456d827312d53d8609b84609ebf00f41ac4f5d866217942f482f086b313e41ac47638f661d8a37bc7b30ded3d6e19f817d1e0a3cb47acc7650df31d3437c4edd8a523b727abc6cf1eab0f5425e4f538d9e075c19d4f51816e038a18dc31b1e9f1b1419d4f4d8d6e0ce27a5c33f09f20d527a4c4fb0aaa07740458f1304661c943894f4781ce1bc27a1cf370d7e1aba79ac1d51e69190e3678f428c7318e432186ae8e6b023c11940e78fd21cd2070c0e7035203827a2c27104f624827a1c1d7097d3d0610f82191bb13cfe08283fc856b0cac15a4f3d8dc21d7279dc03706a93ce615c8edc8e5b1fe43964f378caa194c2754f35816e0392105c1e104153b760f08edc9e67195c345468f81861a3a798c65b07de1262797c3310cc2167c3574197816e074c06e4195832a06940cb4f2d884e03b408a41ed89ea07b2795c51700aa0da2794ced31e4f01bc792c7150dc31fac3704f238b4a174a790cf0f0e2d3c7e2b584cb0c013c763ca87f90df53c6e33485708f9700c4069809e8daf1b5c3e5856c9e331b4c3ad4f1789aa133c1ba4f099e121c5a78ac0c700fd3c4e0ec803b03dd1bd62a9856c8db31d8436c86f502293c463af8f0f8fba1f2a786c5bb0a693c2e36c87d90c011dce3b987e90eb53c2636b87cb1e0f16ec2b641eb8ee61fa4389414f807a077428081ea8297053c0a581b89e0b13f4020842706b13c0e2e385c10d5d3c0620980ef02293bfe27f81ee9dfb18a409e84609df7045438c8ef98fa61bd277bc7730fd21b9a77ac1330c263bce0a48ef18c663bbe37f87b50fc9175e1e585a30ba515ce2d28268810f195c24c4085810e004c04242bb8a3e08a415d8063041915be2b984c30add17462e8869f0bad3bb62a985709dd703dc07a81b88d1f16bc1da4267866a099a346c68d0d361a3a3b7c7b30edd1d9e3f487728da71b4c3b347258fd21c923b4c7690ee93ba600380030aaa08ca3c8c6d90f211f0628883668dab1b543e047698daa1da239bc7770fba1e3a390c7210fd61cda773c5710ee61fa43e34263866a098a393c7210fd61c9a772c4371dc51c7e3f4871e9dc70d1c1af4ee1827204ec016433b865e0cea76fc5d30a06175276ec06704193b6e3a087f90fd93b66039807900593b5e0d381ad03253b560d481af03253b4e0ec81ea9da31a8434d816905e53b3e2de85bf1d313b3613a827f12593b2e20184151b8134a619f841d06a500ce0198ecb006200d46944ecb806633ac01d8cdc806700cc01c803f19bd) (ReplayFast.packedGroup 6 0x2f44606c0430a021bca600cc01055e305a5ffc501008641f25a4c08d20f11bce7fb81ee86c714441b143038de60c0c60b842518210c0e37983ff20e22f4401f83031822108c601850d06be2d2438d86f71df204425fec4530e9701741bb43038de60c0c6074719811a028a181c2ab18020a8c5ff86f3021e05041ff8bd10d4e1a84199832f0c820b6410890470e321d2c6088423081a300c606850d0bce1844333868b06060b745fe858f20c91bce6088bd103b21bcc60b875917a241c401f871b0dee41ca379d07117a200fc3798b490e361bdc77c811496932d245e8821f208d1bce5e8803f0de6300c28090750e3607ba83acbd10a0200fc3b183568de714341af842f181a1bcc77cc17f20e91bce8388bd1007e04543798ef90f561c6483f8c07091612a283fcbd107222dd47ce8c14a0fb07bc83dc71b0ec60d5239fc73f0dfe051a83cc71b0dda028a607cc0f0832304283bc5e70c2141d61558c00a0e704540be8b74a0e303bc0768c0d17fe41be198833320db04142f9829c9dcb012477250618aaa41845fe506b97a207bc27f9069855a305a833c6eb013d419619883351fad3c1e2778f06a0c7022c051506186620cd42a885530492026460346eb8dd61c5a7fec0491ff9417e288805106d10fe622983f8868b17840798344a0bb143421a835e9ffb14347fe505b83de17fc82cc7d30e31415e0248ee2a0ab14341af50538a0e0d7a828c5e71ef9413e199833500b6081a703c3d11c0d40be236902ea09b0ca432687b8a0971cec3a74feb83c6078413245f18be23faa824c64d0ce9401e0168f91200d411e01f81e6a08b1b2c0ea83d9097908e613382690472080c27550438d3a118a820c1d507b21b2c25f503f83520ed20adc13702b540f60e48192a07705cc3318498816b02cc05a802ca0731b247cd503783a240d636184bca067057c32682dea013075c80450318d86163c188868aa05f04cc309844ea05b1cf43a247438e861f7a815c50106ad065e1668196856f04c430a82b6832f1b3c0cb4d3382fe06046995029827a1192812c6130c6129260988133149103fe08180ff0371065e0e980b7032e409419d8305062a0b3c15f902904d2016c7bd84d9048e00540415029816e097c2d49027802a00740414acb8c9a192c565502584ce098c2d682cd057e3dea7a7c3191e9d408e2518380a01f25ac58d83bd1601175e36685d68cc31a6c32e86611dbe13aa381c5af01860eda2a7c135201d15362af824482471534267854e82330464091802c8e030fa4230414582be0ca40df87010306032c06887090dfa0512380c7030e021bf436e80cd028907f602781fca02316bc808502184c606cc15e501f8aca091a80ec04500fd406e09e8462a0330ff422250179f2209a280ac34d0696125a809c5931f4540460618268a01f185c15a500d870a1a6c34f849b201706bc1da50098d9e12f2803c23704cd1ca637b8728a00b14a403383769e9b030c7a650038daa1d727f6c3311fd940060228eff00593ffe0a880451dfe01f27fec43b1dc53fee0b982f29ff31c143aa4ff79f860d5a400c6c31f5d059e365880082cb05940b38ed89fb3057c7ec4ff582ca059c0164fd985fe3f627a7c1d31e9d3fce34e86a30d153fc637787d09fdf18843574fed8cba0bcc7f5c5ed0d5d3fa6366833a9fcf14dc7f2c6d50e293f8e34f82689fc300f40514fdf80ba01fa7eec2350d361a7c17a81af1f693f6e35282f49fb319341704fd78abe090a7eac50d1dc53f4e3658fae9fa31b342ea4fcf8fb21d427d1c0a7033a3e8a7e6c56907353f2e36a87c89f9301a40f8822e9f8f1b0c7aa45a984c609a42d482469f8b140402183511da63f0e38e87649f83074425d4f8386723e0c0a44fbf8cc612727dec10f028d3eee2c084ea9f73161c2e84fb7816e3ed611a826681cb075405c80e49f6709241284fb1826605227d7c1cd09793eb628e83b09f5705ac24d4fa988263a9a7d3cf210ae13e960b9866309353e8e170823104cd3e8605b82669eb702dc7ad4f958a0a152a7c4c65709353d560ea8f549f071bfc3aa4f799dfe0202246c1610c960f742464f67816e08d47adc5a504cd3d362d782669e8b147c7bd4f3b8a0e14742a54f2d8f221d8278dc64b09191cae00b8f748e1f1cac3874eff80ae01640dc4ef583461ef2703c5a3076d34a627e8f829003161c79147ff8b4a09923fec23105c11fee33984f70ce91fe619a8f668fef11b477a47f19b1a3e223f7c4f71e351fae1988f948fd312b470347e3866a3de23eec27d1e891f061938f4c86b30cfc1ac47b5867e3cea3d9c0411eb51cd62ab87348efb0d043e04759807e3bfa0f6c1d903d90e0e0208f2c83cf07640f3423383ba08ca1bfc34307050d8e1a0836286d30d041b442b786560ada0fec1db03f907e60ed81f883f7076c0fd41f783b607da147c34306fd096e196825a83d307640f441ef83b207ba0efc1df051d0ce6193833886ab0cfc1aa43e5808234a21a8c33f06a10d161a283e486cb0d041b2436786820d9a1b5c34106d50f861a283e087c70d141f143a589620e92386c7590e191d5e3ac87568e931d643a441a38f6a068a382c7b50e091d363da877c8dff1ed437f40118e9a004238ec74d0e391bbe3a686ee8dcb1d3437247398e9a1ce236dc7b30db51ebe3d987ae8f0f1ecc3c346ed8f66)) (q (ReplayFast.packedGroup 6 0x1bb436a8b5317a21f3c5c24bd18a22014429a806f077a0d9a5a9c009006a0c0c5d58c7100a201bc0688b8c92e30324181833106660cd45a68b5317a230d45ad897118452d4e5a680c906062eac1988333066a30c45a98971183d2d36064830306620ccc19a84d909c2083c00f805b053a2d325e8c009040e13d40f483258e2a1b541924ae181920c0c1988333066a30f46158b6712e3092402d802518151f16004820709ea0c0c5d58a9915c2305c4b88bd10aaa1f1460f4bd1840e16e400484f517a125c654c8ae1182e308c2aa897095c3002410384f506062eac5708c7118da16e42a98bd183d22d8e790856c95c3002410384f515c21f163cd87c516971c740f44ae1990a154c4b8c207001213d478481e881932d8c004820709ea0c0c5d580c915323b4c4b887171e1e3c1c2aa8553183e305c6364a99840e08840044971840e14440648b63001213d476987150daa3c323cdc51106d316e429a40f18702028c2518eec819303c45d08303175631fc0648b630012081c27a86a103560884769871b0e2a1bb436a832519560e3464b8ccf011a027c05180c701a205f45b38bcd00b641e425d43258a222e72078c0c9040e3dc41818bab0d5a06dc35081ab066a0cbc1c98391076e038c2ea80f1170a2e345c48bd10b7e0e845708273153103c61818ff70d5a3dc435080c9072617540db81ab01c60e445b18009040e13d41818bab06620cd44b8822301a23b4c38d86ed1fce027c0788089210503c65b18009040e13d41818bab16ee307c5a58c2300a2088c0698f2881932d8c004820709ea07641818bab064a2f6c03482231da61c4c38d87150da61b8c3b186d517a62ce46268b8116ae0d04288906b21120da40378537038604cc36880c901e203cc386879b205d2f6e5b18bd58012081c27a81ef16c6002410384f50e361d8c1aa83031fee2d3a5cec5bf0a692d8e004803500762d8c1814769801200ec0218b810606081c0048035194600ec0008bab07260e445c28b8d0ed22e2259fc009006a00ec59f4b639fee2cfa3b4c3a106cd081e1818ff71ee22d8c5ce820719aa2f54261876897ab3dc45ce820719aa00245b1803517aa15445ed8c290aae324c1c88c6103de3f0c5e94bdb801200d419883350492022410f80d120ce3b4a3b4cf7106062eac63d8051098241fc1c98391194e324c1d0808d0ed20d9a5eacf71040e33545ce800916c600d40f78f7106062eac63d87130e361d9c3b18bd318c20e4c1c88ca719260e84046828e97a7002401a8354840f3dc45ce800916c600d427d820717a6324c0468bd50e261c6c38b87670dda3c3c1c080a30ae2128c6654bd59f3a00225e9cf7100122e7427d8b63006a305c6148bd3043e3b4a5e9c08b0e361bb45a2c0d1013d081e2aa85531852305c64940099ee22fc45e980090aaa154c846400986062d14199833500b6083c26d820716e200e45d380f917aa00f45eb84cf17a601a465184ef0012001c78387c70e2217741af843b17f12d161038b4500622dc25e9c20717ea0c0c5d58bdb1ee22fc435681b70d4206ac5b8803d17c62f5a3e7c30317562d4c60f80d1182e027c0468c6c8dcb144429a42078dca3dc435686a1066a0cbc5f88b7117ea13bc1038bd30aaa09442e785bb148229542b682731ed21f3a103cf7117e216ec10382111ee22fc41818bab17b6305c5ef855309de144429a8fcb0ad9413e3738767051d3da63768fe696af2d3c0288c4c92e306dc35683b716a62d6c5ab85bf01aa0e844b846e58dca3dc41818bab0d5a06dc35081ab17e22f6c5eb8b7117c70e4c1c883b717c62f7c1d085d501c616fc06a8970840f1b947b8830317560cc41998335040e0824026801d09b209245f88bdb17a62f5c5b8808b1ed20e4c1c88be317be0e842ab90989ed30c0c7b8904f168a2fc435681b70d4206ac84380dd0b9e3da284cc77d0ed31da414750978dda418a7b4c335065e08947b446e586063fdc372509584ee09fc541509384ee09fc4ca5091945609cc51046e5869e3dc41818bab20fe2fc45ed8b4500a208943da87650dca421c0374f7186060ccc19a82291ee13c967929046a11f0cc419a9084a11b2f4c60b8bdea11718f42a250898116023460d8c1718a1421e0688b70a10b095412690838abe0922840d07b1da53c2e785876ca0ff41fc27a84f317ad41fe630850117e141f65058273142103e6198833301f20a7283cc04502a601fa83aceef028d41ce13f8277150941c62138e3ea0d70144038506981a201ba830c1e91fca14ca7fbc227209d3f9e045809e9df31b5429a4ca397560ccc19a850f0a22083c02d8b52982f0cc419a8c158ace02641244c11806a07b2607cfe50a692efe651817d177d2ede5c28bb702fa31da605c20f09b60a72603c7910ed9300e27a8fe703d9300625880b103452f4635686a1077617540db83b7173a2e145c483a10b7e25c25d5c333066a2dd62948067041d0c0e5e8830300762dd2181cc171816303c6018c01182a0e445ba8c07011a0c0c38d86ed01aa027a181c30320d62eaa600cb7520c22f4427d8c1106062eac7ce87171e1e15c43f7866f1801305e6078c0318222f445ba803b182e1c4c38d87170ece1bb47878393071a305460384fb20c23bb404690230145305e5e88b75181e300c7ce83931829303e60883031756303c2109068981f) (q (ReplayFast.packedGroup 6 0x3cf679e87b4a15f02dc84350ad82d20bca855c0b704c542a6150818ca14f09cc52050a5803a01fa851c1a5035e0372850c1c903193c1e2638f06a13f01741ba509d8bba03b40ef509b8b5e35aa5d5cbab06a90eae1d58d6aa1330ab40ca508d822a003c051508783920372841c0ed1925420613c8a54969b1a9434f8b4ca0ff28ec835c27114bd401e7f5900684733d9411c46618d4a19823cdc03b0f350da62778368a0d300f41aa4b6d80622db25d0c4ef1741419e429880ea0c700ec7695051807e3b4a7ccc4f31f3140ce01e8356891b12842464ff784563fda0fec21d03f92eee2868bbaa0630bfc81943f9885a0fe27afc65920610cfe19f8f5e9eaf074c7ab473583ba1cd23acc1d90eb1333e1e48cce886710cc8284e078172381a82cc1a5035e038a71dc5110a2638ea429c26f10a540ae27987b48de7140421186f2a053022c2aa8232a03713f41ab4389871202f41d950038c52406a7fbc5050c7a33c27e5c5190a361aba7b8c1d91ed71b447b4c71303cd3d1e30a82b49e7f05ac24c4f13839a12e2788c6a90d4a17d46744f0d845a02126b5c52106e9349603081b899cb349406b80d519c9349669280d11ad53c2613f8a509b9310842138dc89df7144c0fd4eed838a051a41cc1e1069214a479b4837906e20e42754ee78382071c0e288d499ab1eac3c745a78b4e13aa667c3851997403425e81a50352126c35283b4997302bc1de8595074d32ae0eb86cf0975329e2f4861099471a7c35286849937074c0714c9787ae174a649c5dd05192e3601f8efb1da52b862458b8d15c1323e5ab8c858ede1c6a618c159008e30c263fd0591da531ee156843e9823088c6084c77808642025cec4f504422e72638c181014531b68018f6a987b1c746114c218742308261dc55f048d30d600b8ee2986701140a88c31844e2f6a615c50b1dc530a62af8590984713d478946d98db20d4a610c0550a2e0d9a60fc77306b1303e286843520ad302e27083fc980302642b3838a8ce33f3c3384bf98d160aac3424bd597aa11125f1c4730f3f1e7c3ae4bdb80b6020a5eac34d1e7d2f4e02e837297a31b0c7cd40e98aa613e40744bcd87a63f4a5dfc30f1eed2eee217835e976f03b42ee81131e8e077a5d5d0030a692e861128f0c973301540fd4b918a92152c2d18638971b132c1f34b898e3a3e725c2c221181d2dee317847096ef195c24a479b89de1e6c5b8cfe51da52db606980a496cf094412a830b04912d6e046809e96a702345a94b578a2201441b34b538aa60a3a0fec51303f92d363058686969718a48144a99811a154c773828e92e3084c7694721808640aa0fcc3390ae218c207cc0f90e263b4c26284c1051a1c840fc40f98e3e039c07c43038606306a2f0cfa71da503ce07985e08de7010c37945e18bc20f9a3e7cc010f791f165b88bff17010c960bf83248ed31c6c3b186db8a02010c1aa45718eae1f9a192c25913a90c0e12c8008840f138430841ed8a3a2ff207cc1f909920a32078c71f03f503a61ab8f110ad90326169807e8013002410384f515321da401a80c901d207b438d876317a62e02074c0c900121da401a80691532081c27a8303175607b438d86e30ec62f4c5ab9068819300243b4803515320c94064820709ea0e4c1c680e9187a2dec6198c3b0aa6023476987130e361c5c3b386ed1e1e03c2074ca99064a0e341c980090ed200d410381d906062eac1988333066a41bc0f687130e361d9c376857101f20a740748025003e083c26c82490f9e1f141a1808d0db6028c0288bb68f8b002454c832507260e348378769006a081c18181ed0e261d9c19883330ae20a740128335003e083c26c82490f9e03e438d86ed1842323c3e28bba8ae300243b480351532081c18181ed0e2e3c3c389876720de0c941c6839306620ccc19a84db0bb213842f4820f003a09243e789710ae230846478c9b167f15543f749719972325c6678c2b011a155c4b8457180121c5c787871b0dda1c4c3b38769006a081c27a81d906062eac1a18553011a0e042b887110146128c2888c768f9f2e845c88b8917322ddc2a9808f12e11da61818333066a1da43e78b4b01f2136c107805b167d2d2e004803b007e2db2570c08d12e3122c1c047cf8f9e0c0c0048a99040e07b438a86d5194613d478647cf95320c945ea83930012081c0f6871b0dda2d345708b531742333c3e2c17d20c51da654c80c90012081c27a87690f8a420461747c58ed2032454c83250012081c27a8393071a3b4c61e8c330e2e16ec2a986d68ed30324004803b16f50c963e280c90012081c27a830306660cd43e78325195630d40f487130e361b4c376876912e22d6c02d820f09b603e45c68bbf20c525c63e283251956002410384f5060607a438986d30ed21c5436a871b0ec61b8c3928bab18e214443e781d900a22f4c29a806f18aa0e4413b873519090c963e787c50012081c27a8971064a00d476987130e361c5436986e30daa2f42192c7c50012081c27a8325007e2d4c3b48b4b0ee12d4e064830306660cd461e8b67179a016c07c84db041d0c9610387c50f9e25c400484f5064a3b4a4b8c009040e13d41818bab18fe07a4389871b0e2a1b4c37686d50ed225c46518b9c92e30c0c5d58b8501a63f9a3e7c009040e13d41818bab12e201a401a8ed30e261c6c38a86d30dc6) (ReplayFast.packedGroup 6 0x444e2908370a1f708bc160820e95772bd44f782ff15752ac60998131156139067b08e40a1f3078c12850eb8d761af458d50df93f2276613a89d8a15b2c2413a8a8ea0eb2b5456d846915a5408654a827516353b6e2819104841f1ab4352869f041d3436009801501892a46030837494cb0b3c4844a4987aa0382107c527041d29060d38a64947f3b6c824418588de061250dc3191ea525962d085a30d5211bc23688251046258c4e88964943327445484a1787d633a250ac01d017e16a2507d0750c65283635981bd08de043c2fd8852852f0a5c85649bf8a5a08ba408c1e303c2079481041d783ae0b54408491b90ce21942754811902243ec16881d6922b14642a4485f80420dd20ebc1d710be0b4c48a49179436294248ac81121f524361fa85f490bf0b3c0eb480f843e34320ebc1d7132115c60e083010f8215c488041d794c2075c5e690df10221a7c4078a411eaa245a407c3171ea5075e0eb869f1eaa29444088a1a830b043c0e28301094a1f043a987550dfa1c140c241d79ea60c640eb8f5321be204434f8593059a0afc1828a5f1eaa26fc48d81bd0d662434194864d02be203c48a8a49095e184c236904d0f7a1eec37d81a310be03340a4480f8b42168c35484771ec204ec407490d921a283c51b49d1827633a248ac915142e09bc51f45479ad611920ebc9d103ae151a4e8c54721f216847a98811059a0afc15582a9041241144df8a15123606f408786b30bf643ac50688538262185487b480f8b42167c40881d3101e214c674454790220b345058fc721be3d4c53482cd1432074c2a389d1021e29c42fd82ab0552438a78ecf1d205d444630686889ff70a5c7fd510f82e20912886c6a50d3e28f2875cd8704263642532c1b301c523fe14490b490bf23fc532890a90a7214c42f4a3d8b061a1250aca151479437e86f8811059a43aa885c5590b214426352869f0d1106160c28146891b12bc246864b220f1e943ef45478a32151a882c5190a89169e2d585a6948711ec521413b88ee04ea881c29705e5440635985fb0c61204640885a514bd3bae3568eeb025943fe52e8a6108d2296a408d0cb102143f6530899121f311bc52d4f0982d22efa408c811059a3c22879c7e1089e17dc81250b58d4a1aa41f586050be904ee1f5846108ba04ec1ba4f61869a0d2422e45f383ca0d342f984ea889f185c09a86a50d521e6439e844e9023169452f90b5032e204270dc1e303c242aa2a7c54f1c35390677084628a9f0884720444f889e153c1ed82890be939061098e40902316944084a4387d63d82408cf3514bd203e408880f09d5286e51d82731221283e1378a0e937f290c4df4a15922609bc50a491b9236286a7c1c091048934460998f82949f08841098d1083a7074c527854121f243ca0e9ca4f0b4a074c87dca1321d329441368a3a83a743e4874869f03a612f287cd0e907ae293a6f0c2250432087c6f050e99222293c2d290e9147609cc52850f7a0ea18c287ac615209943a616690e8a1e715fc2e8507d8afe0f4c2e84909a0fa43cc487826d121143ce47f907da0fa09e41378a38a1e30f4c80450ef827a0af20ebc3d303ae40d2874ca131222293c2d2826f1475438e6e782211b0d290e476826f1391246e48d826f1485293e52782cf21c5293e8748a4f13253e7e09a844e94cb04c437e87e1029208940504a4fa1c60b348718f531f3e43a42c98a0b0b5e0b4448b8a6f14ca070c25880af149d43a68748f351f3f3e7c87150ed80ba0eca875ca1304e228ea874c2cd21c5439e0d28498a1cb2c6c2378b08a1c7437c52f50e19e3a052286fd0cb1e1143461488bbe9e8f04c47a344518c26114285cc4850975429e85c89171483429c52a4a11a1a2284452a826d148142ee85d8a5ea1bb3bac09f45178a2e0daa86dc17302da0fea86cc035182201447934eef82923bbc31840f181e21c4a774c01f00fd1f4616690d68aab15542b687c70fa21c9438e8ee91da52e6628b8b98a1af3c2452f4f9f83a63e7c1e684d1099e065c2d847318e621c5476950d583820c043e050d3a16a297a3a8c7a50ea143465088a18a19f07541ea80e29fcf00ec3758fe6a19b00ec00186eb8dd63b4a865c69f1ea907ae3228122833707ac1c04185833606123a1cfd90c9a1d0a864c32902be193485250b3890a32aa505ca0b1432245c1378a40a10342cc50c9081122d431e1ba80bf04c5426e105806721351c8e28b80550e4607ea85ec6bb1f053e7e26884cf1f3e42f40714f83838a3e0a862c04700fd341616780848417019c1054cf799ee086c6824ddd9a0208646ee498f8d7607144c750c3867215c431950c191d611bc4bd4dc98dbe01ba6d9cdb31b92373a527c30506320c5c15f8a4f14e22744525832902be193435990a58c2a04c477a4e1b9c36086c6ee4a0b941609c413e89088e4f1c9c0fd4a0b91fe09dc5054f099e122442825c01521493cd6509827d1221263e15b904b06711dbe1ea8f348e471c8c3b78f2a85cf0b9c12348d7931e09fc46b4a11942209d413d8a0a942328441388a38a17f1c9439a50bd817216c285dca5104ea28ea48cc27f123142e685c827704ea243a85cca3904fe2422052c6ed16b5028630a86328007029400180a0a16300dc85850b780ba3dca859d0b3121e09ec47f50b594a209ec50950b384fa09fc50850b180de)))) (q (q (ReplayFast.packedGroup 6 0x9441188ad5134e26544cf89a309620cb430a874281630b3486580a111aa23ac46f83011dce0b0486588df1332168c47184b111d21acc46c832d100e20240eb859311b6185488f874f0f72413432588dd11ca16842cf86a5051a0c2c55640a1859a26640eb8587014227ac0eb82552196266414685a105820be405080b113be070c13989ab127a274a058c1d7133202842c381d72196266414688fd154a23d412a896505f20b0449e88f08143075c4cc812f0162432c12d813b147e26640eb85870582266486581d7061609442d0828d13a21acc0de8ab701422aa209dc1bd04e6061418087c10ea61d3c14982b302750a4e013858704aa0944185911682771d04359828d147e0c2c09d8f631fb104ee2d0859f09d61f843cc85a30d5229f409d8a7f08da2d34879829314e9096e146825b147e0be41858abf1db6168c57280af0962057c0de8a8d065a1c243cc88a50b42167c45184eb0d5205140878aeb0c0a04ec578846d205e113c1ed8a7b05263c4212dc1bd0b460c9c1398a9d096202bc12d911f0eaa28fc1858a8102be3b6c0d1428d8b0244a412a830b05190ace2c390f88343078c12640b1825e06f44cc85a32196075c2c982b30d6606844908953065a02c42588a3f06160e9c4a141a183ae432c4cc812f03420eec89482b3074a06f42d0859f0f821d3c28a84b10bbe0c2c396861909d60b040de87c10e9e1d040c286b32196164c3978739102624c239cc1bd0f821d4c39e874f030a24f43a28f4708da252414490b512951cbe359891f21ea24722efc1d7147e266228ac1bd0f821d3c2d1851512490e9635981bd0b4616842cf86a50b260be447983010582207c4908953104224cc275832d016212c47fd8af512b2192c85242b383ae26640d083bb225204bc0de85a10b3e432c416882f09d6096c160895f223e1d4c39e8941127a3d1c23690c1051242d44bf41a183ae04bc4cc90cb0566096c2ef8a3f06160a34865899903ae06f451f830b2252068425886b30b260e944908943065a0e9e0af864d214a0b0449943a5a19626640eb8211037a28fc18581a1096216842cf85b30b261f043aa874f0e9a1d041d383a506c2186439684eb0e5e0b043a081850d6606f42c987390e8a204e82690311272184c14490b512751ce64988949127a119c2368a1712951cbe142891f0e5e42fc7ec472d9026206c3a282c1102d186640a881d0e8a0b0440c41a189621acc0de8593034202c449088151026247c0c287c119d21934493874f0f721d04309903111fe24a22efc1bd0b46254c49287c10e9e145651f830b128e1d141608936856706f42d1895f125e25d419380b10962096c88f874f147e0c2c4a7815f0dba04c41608940825f2a54097428d8b3e17142e190fb04a2412c124425b85f228fa097d0cb1332168c4b9892d0162261c4ae83010d6e0c9c41484b1105606f40eb83390eaa04bc1dd912919d206f43528981034604c4160893e825f432c4c3895d060206f435b83390eaa1d344cc85a312e624b405883270962164c1d383610e9e1d043968755219624b40de81d70422164c12d830b129a057c82690310346177c28a844d056604bc30c87390519096e2d9859304aa09342e085c304623a046fb825b03e238ea4b9c973153609cc57149879432261a7b1c2310b0e094276dc131058229ea556cffb09d529ee556827314f53b361858a3f8b0e09524dfc1290329051e084814691e723cc47a82ff12851d1639d8741056e09647ec420f947e3f62050c131046215841248fd9003a1d1410786fd0fc205240508069137d24f630a90c30a5a04c485e8fc9131d21ee43d893c933b267413989ac969b11b4817902507b617dc7884af592b2058447a48f385fa0c044794a8fa0e62a3c5744aa78d4a1a7c8884aa5838a06f447a4a9f95de09cc5524a8f84e62a7a53cc95512f209d44934985930a257a450c5590b1613aa43dc8a104fe29e2415c87b1055277e4f8827313bd2866553827315ed23be13a88ee9143228455549d18b461aa47b1846f151e27424d5c273135628644cb4af384ee275a577caf504ee2a3256ac273132d2a8e30a90c294333d8c2378a18930305840af8980950f0c7c5a64a778a0231da28bc0550a2d24f64998a871279228613b8a7690f72284139887a9543069425e4a8f90ea09cc44d4a7984e629e2543c275123926661668998930b24bc13a898493a3225c56989d115a928662d186a910ea21cc50c8a8e93531a7c25b4981929a449c4c049999352432c4cc497d8b823b6a4abc97d12ae24a24bec97d04ee09cc577497d950e09fc550495792ae09d44be4a9595b626ae1398a94933726ac139899a951726644d4d095225526664b4895104ea248a4c1c98313322bcc1398aa293333b345454983a25e260a473c8e72126237c13a88d891cf26a44738273133144be766895ca25b0a4c2fa50fba1f60952895ca9304e62b6287dc30b21f6094400e9116942f1aa422e8f61142d418618e824c9c7738ec27a9060a25315042c085d0a24f0c2c7fd512587ae0e5a891c31d04a90f3e0ea80b9079e038a890c6bd0671447e35d8338a23b03ec09649e385fa278a741ce830b763a0288dc0b90765430e35d90c29e5300d47944f27806a3c9c0f343ed87da118288cc46f08da2c124dcc9b1136611a44dc51178ac2092288ac5072209) (q (ReplayFast.packedGroup 6 0x2ea4782875d0f022b8a4e0c4ad15e1053e03e85bd138101f600084ed1486010c52686db0eb61d943b3871d0da62cec2818cbb169a01f43ac8bce80fb2cf426b84d5096212b402280fb005a02241be8c99012e02640498ba3185a052c0a7821100f92d3625884af009a01741b28c809677290c36d875b0da61d9438e84b1095e1d645e58b3b009a01741b28c7c967713b40218a4d196e03ec0228b3b0db61d843d6875b0ece135c26a84b1095a00b4666808906fa325404b8093169a1084254814b198205dc39c4b4d8db61d843d184af083611cc0a0807d1627084453b4a4d881e3352521cb4d17e5000606384d3096212bc66f841b084e103c5218a4d07821dfc3c086d30eba3d2c000836517ba2ea45f383f917d5290e06384ed09622c4c521835499bf031c276875e99ab0d5c7968bf9895a12bc2ed83e09627010c5898b4d8a062fda3afc4b107821d7c1a84b13807a2e7a57ac4ad095e176c2058af519aa0f8257ac4ad0cd2102c2534ae583aa01fa1acc4ad095e103c2ed8ae506b12bbe02184ad15de0d643b087ad18f22bc633484a695df108463c4ae59e5a0f823cec78b0f392b8e2de83be95ab1e8c3b64acf896212b42a9837a957f1dac3c18aad81ae0f021b1c4b1095e0d8a552c047045a020254fc75d153b1e0453e4a9b98462e9254ac08d06f92a4e0be83e3151f33542544a8d82fa12a21f1c4ad095e03bc1f14a8786fa29ee3b387a6945f28bc64e8a7b0efe12c41e080d5174929fe2dc83be94fb16fc1df4a7b896212b43b3837d011a2e9253cc0fb005929d60d3845e94a71b2c25b4a2f945e336c2588ba514a616f41e2c0d50789294e3c4871d1f3a2fea527c05106c928be517839118d5293625886db14871d7c1e04a2f97f6140425886db13821d743c083c104fa31da4e0c4b1138125c62808970945b00c4037470f83ba1c3a513c5791f7528961e880b70ae628660338a18944740fc25c4a2183a212e250fc3210d1914e629f853909d528662948374942f0ba480f4a098b4a15cc4e8c9d104c9281e26c84d10a9527a627f905a93bf099413380bf041917ae2f785eb0d5d274e21084271b05274605d824693831b6c3af83be8e63056478642838e620a0a3afc7830ebd26e61e985d4935717942f186ae934f05641138084934708a4678499f8236049c7c8499d8d8e3c8a30ec5030a89186e30e861b09d5266e16b82d3024526065ad8ef716a5241e36585d488a304cc23684509207240c511890704e628b24acca8f14f10c5e5e68959023e065418b8981219e261a4ccc55d0715265629286ae93133f2c2a2498785a642024c0c1cd035e047c0c7497f873230ac1ca4903920609fc13a89009207287c13b890292eb401413485af2225121e3648487097525ce7f5802d1f22016c134481d903a3abc6d9496580320084040495d86960d1c1cd4959863a047c0ca42078a12081c2c8495389b61512489c91314a609fc534481d903a3afa42fc4df10bd219643288670059253e26d8a90929b258c584827f15a5252e26784d90b212526161820c928f020402b805d076d250e1bb8061076924fe02e808092770c7c34649398a7e14e479b45418a76150479b493783b208540278f6a926308a40f5492f843e23a2496c519211524a617e89c0924b0c547a948dd86922372490ca27138a0bec515491d938628bc17f8a2491ff0bf450348fd89f241a23a2c5010e8923ce0e18aa4852f197414b48f183a242e2474c4fb20c5239632b8faa91c71884521420b8a52082a291c5232135237629084ea91b7075425e48d9802e007c04148d58a32141c2a448a58032008404148719cd221c453b8df8914301746b545b18a3216c244fc237049921e63f88d8d083a100c6e148719d1a38bc10b8df88c3318644388a9304da2b62438c27104f62a0a42ec0451dd5215e29083ad213d06b60d6849890ab0d5c417c4a7105b1eac3af482b8826358a40ecec70822373a397c81d0e5e361a40ec40f084e360240cc7810f9215ba40bccdd10320604111881690331c24673881902f6361410a8d8e902b207440a8223042a390a387c5570e1e1cd240dc81b1a05101e20384191d8920a620f8417080a3702410c17d19dd20766878d03042e349a40dcd0719fa337c67587b319f120666a582151a99205e6a5821d1a71205670e821d1bbd204e6f08a4f19ed201e70a87351bd11e6627e8e2285730ae4158474589f213cc710474389ea13ec2808ebc8e7310b488e458b8b162a1a397c4111c311cb62ed86008e131c2468e8cfb042e3422384c7091bfa08746eb4709842a088c71946879c0635f42098e0c8c97192c343889f04e221c2343c27b04da21e2325c85d10aa09d442b4619944228ac13a8a328bbf182c3018ce88b430b6414f90ee865b0cb42d045158a2a29422d0c6a50d3e2fe228ac9cd05f62932227c0ff07ed0e9e4dc9119161611ac58943a59b82103c6d8432d8b1e075a178c38507650ace88e85f485270bc48878f76851b0a74158424f846a0c2c127425b8b5a096c30188a084b70c7c352869f0d0e2a1c3018f64827704ec17e830113d104ee50482fb159d04be54f827f15dd028616981d71332161c0eb91231332075c050858501630c7c12a40a181620284166812f131609cc4c4412f83ae26640508ecd01620b344cd82c10b0e267435985a30b26) (ReplayFast.packedGroup 6 0xefc03080010eb90efe03085b9145e0004258840516760efc3c287ad13820ffc2128ee300922ea2202c001145e10141ff842506be312a202ca2f09e201842dc866913821eb43d787cd0fb63c7a1bcca2f00c20de462f8a2f00c20de457a8c59080a0f142dc84b109da0efc26d878917fa1c745a88c1117b11016517806106f216e42588531080a313a298c0610b720004258853106be0efc3bf86d306c62d5459d8bdc8a630f1403085b9145e12c41ff842917e61dfc1df440586c614c43b543c5945e01842dc84b1095e0f142028af5196618bc20b83bf17d611c2298c783077d101665f8cb5080a1e721e2ca2f00c20de42dc84f1000212c41e2862f077e1e143c087870f461f243e188190a620ffc20b84c70ad619ac2a6875d86be2d8459d8bee8a9b206420f8bb50552310a1e2cb970a9a28bc030837918b616e400084b10eba2d7c1af83ff197e27043d4878107891d76517806116da1e143d68cbf16f627022a6ca2f00c20de462d800106ff01242188ee286f313c453f87810eba2a5206fc42119a101862a683bb072a0dfc2a68a2f09e212c403080df153e0d4206fca2f0a9a0dfc03084b1095a12bc5c18c5f168e313c06f8b5116da1dfc3c2878b0f5a2fe42548c5902fa114c5da842d00fa0e1459040df9672037c62c8bf90f261c746118bd881bf017425684af08a62ff45e984db070a0ebc59783fd01fe121400b8ae480c31dd462f840b18b210945da80fb17060ffc25884af077603541e0877f0da60d8c627845307f20fdc26d838517fa25bc0ea80df00c20de23bac4f1096210842138b9b179200f41aa875b0eba1b4c3c08363155a0f0463c8153008a017478a437f8a9a28bc1bf87750f3f2b8c62d477589e21e7c3afc41718bd0dfe2a68a2f09e20dfc62d8b9701aa1d7a1bfc54d145e13c43cf881917060dfc3d0454d800228bc2568a7d151e0e442a68b97197e32340a787790eea1e443d6878116da2d7c1af83ff09522fe40be8cb308622f1a2a6c001145e15341ff8b050efe1d9c63a814f1736109455f4c7587fe3244212905717792c16000854d07fe0d7c5178aad084a2afc5b68c4a957f415c5b74aad97362db45b0454d800228bc1dd854d06be2afc5fc878d0f1e1e043bb8aad16da053c5ac4aad89622ab45a04abf86be12c42578c7517262d045828b87157e0d8a63ac35f095e31d40a78c8916b22db43bf86d320be2c146374c7586be1de43ba87ad0f022db45b0835f095a12a40be8c4ba0ae2d0a5b6c4b116d915362568437085215343c78bf9172632d46448bc3029e30f60be8779164f1eb4254454d896212b425787770f5630f45cd8b8b16de12a41be808f02fe02245bc8b7f0496153461d868f1f4a11dc5934c3d8f561ddc256814f19222a345de4a8f94fa28bc2568cc5187a2e8c6688c4b086e10a45e78cbb02fa2a3c5fc4c4b974630f453e8cc5000228bc25884af06be2da406983c10efe1b4c3c5905f17f2320465d8b0588a62c1261ec00107fe28bc7718cd1009210945e74a7d945e29f461e841719a129f651784b10722312c1ff8a7c9897000451784b1187a105c5cd8c91029e1dd43c083c101a60d7c5b04c3d945e12c453eca7d10312cae25884af165630b636484b697e71b4c3c5836317f231d25f5c7830f411e7665f8cb510321e745fc4b7b882e10945e34b6d81a60f025b2c781077d2d3601e814f0ee60d525a3c3630ed60dfe3c184b10b7e0f12047c4b1095a023c2ab837e967b30f43bd4a7b959e29ec4e04b3b8b7212c41df878906bb1c74608400180020d742858507077617442df84b1095a2bfc6678b14953b007c0964819895e2dea1aec001145e141c5f98b9f0076142c66b84b1095a12bc1ae881902ee333433484ab0f4e1ec436986ef0e3a028c5b6800311d2002c5b280c704220d9449f8c7c90330eec5cf84b1095a33341cc881913e60e144fb4819830205f462582a9179500060008a2f153a318c2818c6718be19a425885bd10320efa54ec001145e317c25884af153a316c317841708e229f63d0878314f92a7662f84b1095a12bc59d8c590bb6102c1f08a9d0f192cee62f8b3b168e2cf41b18a43189d2cf65c184ad0eda1eb4254817d167a2ed25a3cbd918a612c425685bf077e1dfc3c387670f860dec2638b9c9677134c62f8bd9084a2ed41fc8c4f0a222cea59ec4d307f2313c2888bd916770d8c36987bf173913b625885b915ea0efc62c877f0f0a1b4c3d683631382313c2128417176a0fe462d4001945e13b40004a7f896229fa276c4ed09622a7c54a4aef895a12bc5874a958db60d442108bee948712b425784530f6a0e1458747b5896212bc57d479f895e106c31783510f3e11c20a7c4b1095a2a52000ca2f0002290c281814f09da1ed45b48b4700863d2a0a7c7610f5a053c5b48b61084227020a7c75b0da6134c27684b1095e00dc526814f083610842138cbf196a2f241fc8a4f18f1053e276814e948713b45b28ccd0842053e06b875e80030004517407d895a2c1a000c07d09da12c42578001009a01740a783510eb61d8436987ad06ca270463c414f80020174026807d096212bc210814f0eb61b4c1b28aef17b9053e36d8bee800301f400084ed029e011403f814102a62bc41a88a430ec12bc620d8ae3884232fa521c7ad0f4612bc23989c1197d053e03e84b1029e))) (q (ReplayFast.packedGroup 6 0x9245c08343011a037401d800904260be419881ab066a0cbc5d98f8102f6079c4eb89d505fa026c4f0827f0b0a277206ecb810076002410982a1185e03740f380f90e26003438f81f681bb2e0401d80090426079c389871f01ce06dc06e82ad0bba31a20dbc009042600ec0f3828b126e2d3c0a8809b018e412a04dc7170e661c6c376828105f6026a06ecb8100120cc40db81ab066a28740ef800d1df631841168b4f01ba034448f44bf85f208c41264219801212fc5a78219009e3104307830318362f5c01a856b0f8912fe62086430c1e0c0c60d800917022f5c25f803b0426314439a87251ed1190e6208c611702183c1818c1b17ae308c38987250e6a31443218335124603541c78c548c8706dc0d5838f01c5183e1259064897f305c5eb803b211200240db81ab066a0c0c10984bf00aa313485b83a918aa038c11680d5120112fe60d80090606084c25f45e98c7a3e520eec1dd01161b422edc4ff18fe1cb21f3c0ef0826176c1f3456b811612fe25f84c309821c9c11944bf9da603c438984c70e4a08ca078c0f11da50eb636685ce83f3082c0618a18833f127c3f44199890612ea03ec7a50f2d018667485d4800312c400080610efd000603e856b08fa0eec25f8001033220041d686110a1a14241ce419980fa15ac23f84bf00c212c40cf81f9033227ca0fcc06109622be20cfc061096226ba0ccc07d0ad611f400080610bee1a5c2588199033e1a440fc8b008ad701843da44bf80fa018425884af08ee2bea202c51d06e10ebe2f3842f0c2101f603084b1095a2bf41dd864300c212c432f8405097e06940e884b7075e1b2403e83e915f22c0c5688b01030a26ba25fc3bb097110161dd806109623c4c4f9407d8776197c3218061000217dc34a84b103321a442578adf165a0c0425b8b2b0d9601f459443af89321a6c25b41f9821e11bc87b40e59892310c2118bb080c3018407283bb201901f62de8671223d018625684af161e039436584ad162a039436181f90c5a01f4000806108ee184428485050b7a16fc66b406180fa000425683af0a1a14242de80610c1e2c1a1d7c3bb01ca12b4457869d1ec201f434f8a2309720e1c0d4836d09d50a5e0ea84b883f3039436484ad162d01f607284ad075e1b2458b80e50d861b2400084050bee17a41d786cf08ce07e423b807d0d9612b456b84ad16321a5c34885f70c621f9c3ab8199223e0be4256857105fa12fc14b8f5d140a273c11a827513b512fe2568ac083f31a5c25681990d2212bc59b8aed166a12fc0fc4405875e101457744bf895a12bc17c830105fa280c7688ac8893b19cc7e7911e880b039400085e70d3a0eec3c643af8002179c072869f0d360eec1c283b1075e0ed2072c3bb080a12dc23b80e5095a333c5834405999e2bba1d6c5e50bce3cfa0b9c1730cc60bca072cccf01c90bc628e874a81cb2bbc25683bb01ca06a466782f1097e11f458b42f181ca06a41dd84bf08ce11fc3168ccf080903963af83bb093a1d7c07282f108a60eb42b542f187760bc23afc0e508fa11fc2338405895a10144da47378a0a1842202c4ad162e00042fb86970332067c34883bb08090db62d5836d076d101687b810f1f5e27da201c737029d03961dd84b680c30ffc6338cc5083a100c5e78f7d197500061dd80e5096e00041dd80e5080a1e8434e87890f3e28bc258875f15f100061dd80e5080a1e8434e87890f3e01840008a2f09623b8c00980490972069c2318f730f3a2be23c4c7890e011e8625884af15f61e7e66784048f3b330420f8bca8ebf1e7c20d875e8f271b1c2a186af12ca13b23c2c5a3045a245224ec38507690ebe0d783af0939101625784ad161e1e1407283bb080a1e362308789834e12e23c2c3bb01ca1a7425b47759ff20ce232fc6c3096d1016072800107761dd420284b709721a7434f81a7069a12c425684af161e2bf445783eb08c60ed41b6865e8f07168c49c86ae880b039451784ad077612dc36486c308091dd607283bb035212e232fc38709d5196e1d883b30d5206cc232456b8776125424b86a5201515360b98fbe878b1b0c32f40e581ca2bbc2b583bb19961ed4072ca2f08fa03941dd800100c215ac23b83c50eea15343c184b10cb51e0e1da83b103520db425e86cb0a891dd6517800100c211dc23e80e50a9a441428c85a50142152a1e2d0350a9a06a43ba8783078a0ed23c1c4b10eff12b457e465f95423e2232dc77f160113b632d865f09d50396030846708ee11fc23e8b0b09620eec57c89b109da01a406b80e512c51d7627f840b0cda1cb22b5c4af096215ac1c28afb0ad60e14258875d08fa2c023aec56b070a01840008a2f09621e0c666875d0a9a2be23aec06107fe0fa43ae8cb68f0715ac1c284b108ee2be41dd80010c5a1dd451784b10eff17ec5814775a06a1b0c32b81ab147a26222b5c467095a2bbc2b5847708fe1dd44da83bb00c228bc2568405162e20044fb810f0d2e06640cf8691141d1dd623b807c8ebb01845178af517f2335c3c883910ec2318c5cf84fd206519ae05c83b68ad711f4577454d999a10842128c6320ae2f2a298c4fd149913b634b8199033e1a447794405960e2c642fd8b16878b168c88243bf896212b423b8b2286f3146c31084ea80c30f141bc80610b7228bc25883bf080a0ffc2148cb517f22d943c6440586f2) (q (ReplayFast.packedGroup 6 0x18419a805d202235ac1328269035e06a405b8f791ffe0214023854f02b21d7c3d0831701d20ffc30790b312de111c11a85f70f6a0aac60681db11fe05ec13d827d11e9076e6fe821b1bad03a6655809b0f86249a04dc27b04fa2542030c061010a0e5c04d82cf0f31026e0308085059e082c030805d01020e5c04d8909147e16cc0748587008e1d7c3f3874304a2096460a855109b21e7c2b6909f011a1e743e340e980c20c2c484409b8a3a1d2c85b8539013601844b28085069203a470b85c90a06171c30f84810eba18e433087930ab617ac33240e980c242dc04d805d010203a42eb890881d3147485b801504aa09443e48b9109a2228204dc39700ba01840408047008a00bc4b2808506920cbc004809b12121f743cc821b04262fc45d387310a3a076c3a5841d0f52238c513825117ea305c0748bde872f0184042839714c90f462f583fa872f01841e8839707b225e21cbc06107a201740408903008e0f641288259182a13641cb83cb213d0f662c3890287a3018468242918b0e1862071c5250c521d2a030c05d120e22941e8834901c60a441e78375099e136c030907e8523284c071c907204e038c1058925052101861ec86cb00c10a4614885a1879e2f4a148c2d90c521a9c2d082912109153e0ac854e920f241c1678618920f0f5c29c83d11fa217444838a2b0b0e43a2483c3d1133214e41ec890693330cdc30c43d181c6048c28e90b70a72152c1e886cb1dbd038e16880e30c31228618582588c3f149430f874a8f93159417482488f3b1d9c1cf828e81c70f5c071475f8ebe084c3ce475f9a9a088469c40e381c617bc36385390c8a1752071c0e30bdf0b4430c41ab8e0209c2071c3490d8e14e42ea85d30a3a42dc3a580b90ebe15740d581cf01c514e62d188a083571b1c4528a4101c614e43e481ab0bde3fba4bcc30b04a9156e2ac855b0d5d25be508908103ae1dfa4adc58d0afa13aa331c2350cc525567b284eb0abe099a49cc31d032923fe55d88ff13ce0c0456648ff85f623fa47dc8fb04e627723a2c5e707f50fb630f83ec8e871d0c3a28e0b09de382249bc1a904cd24ce38a84c71df124ae0ea80e29233295c48c8a6e924f25e451a827915d1247e7678e82920336d420b8db090332e747f28c228fcf1f9c10d82211bc51f9e71082131c891f2630f84608f8b153c3d087c3883a106c3dac7b50f8608846bb82ad1bc91f0e3da8d8f055a391a3dac21b042636141568e228f531ea4137826d12a91ea65428279124d1e96134857303a7074c88542438abe090a3d0c7a11bb2086c70447a18442084c71b479f8f3e08841098e3c8f3f384c10d8dda8f3b086c6a547998fba1e64137826d12b51e66495827915111e5e02083548f1b13cc2898baa8f131b042ea45a58b4a028229acf070a69090e61d8243012209a23c1c46d02664384228477f816e09a23afc0b90b460f441da4481826e187c24084608db73c6436d475d8d7e1e0a393c48514411a9e31490ee8cdb31b4815460f8d8612ea2abc1b901b6055c04245558752286229fc53f0c350c9626d84d30a890b761d4837484b300547d94241844643620fac4fb042609642de855483b7076c61c81f505422f120facbe903b630e48378cb1197a10340fa8c4702fe03bc01f81150dee1f6c3ae82a3198d07d60ed829f1871076e5f48241197a06ac0ed8c4703ea309c16e8009066206c419a8bc503220c92120c2ad197a1a840ed8c4703ea309c16e80090d4e0cc419a8cc70d1219b412c8a8083eb07d401d8b9483eb0cd41988c151916076c6238009172a084c0f3871b0dda32f40468c7083b70aa4393809b03ea330c0ed83430efd076e5ca8be903ea330c3078c2701161c9c04d8bc5007e00241558cc70eb213fc38981db0aae1dfa0fac75f172a2fa45e2803f00120cc419a8f9d09f61c4c3c48c27182a090c1208c8b0aa202241a181db03e91e265f48b95001209647a4475f97d22f1401f8727013600243af860f184e084c12c81e70e261c9439a877f8722322a3afcb9517d22f1401f8cc31f3a13ec389825100120cc419a8c150556322c66383430aa602340ed472797fe2fa238cc42120651b3601e84f920f63e72356c259205107d61558cc683b7039c0ed85dd01da1c4436881f519251a5e2c391228d2b1b2c2c3869387a6174a348c0b7219d198e185824c82df05bc1f8849683df13fc0f7464392fa09a22c2c04514f10b7e34982de8ad7197488144bf8a861742181d0dd037109c61ca899907390866279879883ef1364268854483e70cd436585a50d5d03767fa818c8137026c06e40f9875242da04dcbd7170203e40688b4f03ee07cc19a8331182a314404d8c650aa6002447481b70e2616ec38f876718c22e645a98c4d073e42da07cc0f903ef00241098bd683e7026c00486ad0d420ccc19781f704de09b413881f31556325c49941f7866a0cc460a8c51013631945c0855301f209dc5eb81b789f62d8c47440f997020cd41988c1518a2026c6328bd711d200ec052c0a50e35037604d8c1b060631945eb8f490f89026e19881ab03620cd4197821905f2026c8328c1b060628e451b82dd05f630bc85489c88137086404d8b8117ae00ec004821303ce1c6c37680dd0302317206ecbd700760cd41988303182a1c64628409b97ae08641988335097e306c60a855f18a2) (ReplayFast.packedGroup 6 0x22c41ef88b7065219447e3845107a6058c250843f0ca212b419488b5115a1ae42ca8613220e1fa2228c45108ea0c5c4224475800e1004011801b0912122a228c539065222c432883df07a6058c21fc4ad116e0d241a68b4b026e20c445a882511021ae42ca80af090d0f7e45383c90a7101de45b800706920d3403b43a3800e22aa176c58f016108961ee8f9e80ef184c30a807682bb0d241a686130c2a10fa003c8b7000e11d436188ad06920d3423b8a75097504ce36188f0800f001c0998474828f16942e74133868e0d3430681250889001e4188475000e0964458400788ea183409982ed0c2612bc20083490696001c0a3879309020c9c35d90bd02921e0c17c86fb0dfa1cec3618aa70d12192432c87bb02ba1b7405383a30772223417d884682bb05840ae4147800e11d43ce81330c2612bc33383ff08021aec0e281491dde1e0c3fb86fb0dfa1bfc27885110f2a40bc1ef872d0faa1f5c3e986d5028e14441938337067a1b94108864b10061c4432787bb0b32229a0a3c6bb064e184c257833d0b6a1ef432788030999001e30984af08ea199c1ff8401067a051c37d86ff0f2a1f94817845107be01443cf80c70f3a0c9c35d86310c66089427885110efa18043ea87db0fae1b8c36a806f0dca001c2ca87110c9e1ef23cfc795205e0f7c22884010c26199c1ff84810d7618c4319822509e218043eb86d509c61b920a3c4750c1a04cc1768401068e0d343cf8793028e11123cfc40108ea18340998347069a1e74776810908891e7623a8f4f1135122e03f848a82bb05740b18841177e43441448f4710791df62788f0b0ef90bb623a8347069a18341764793837a070c405464b8692086c703864a8d2f12bc25688ca8cc30f5429c455786920d2c2ab4539868e0d2c1ca4475868e0d2c23a839507aa0f4c34b88b509c709fc412447589aa138c1a3834b12ba16441e9839488d70bfc7c544698b3a1f3a21fc8cb16962212200c46706920d34200845f034e3d8434e84ba8803119c2008661080210fc23488ac887f0d34233843e8803119c27384d509c613742358837080240e429c88cf08de230a200c467068e0d342008c7b08791006235884d09c6137426a84e7106e00ac1a3801b069a230c096810f1d9636c42008dac88d7119c3c9847508d51e4e418846d116d11a645b8469115511ae418846b11551d7e05788268e870b3c44d4697924a226a21fc347024a10fa19dc315067518e601a84fb16c63b4a245c4d50ebe137431c85450a5a1d0c45b848b05a60b3416088b91062226c44081c515460c044338697108918e61a386391a420d2474e8eb51c0a3594068824089170d1c31c834d1d560d2c75182591162122c759475f85aa1d0e1a386391a42216c10f8e048c73120431c821114ee34043a180d11a8d18e61a3834b10b618e413c827b1c6a209445a88671eb602dc7b390871116211417d875f049644923afcdf9043e34623aec27909011d0e52488248cc31b247e046399bba084c40746098a023b4a2d7cf3d00e115966e384111d85153e2338878827b0f2c1a4834b027904de09b854e8aaf0f3488d439d86920d3425784b1106622fc23f839c8a9f0d241a6847f08bd15361a5834d111615344584539868e0d34094843e890f070c8524481875a226a23ac347069a182421e43ad92ba0eb42c38866875b286c4ae84d509c624942c8439d826e117a176c12908890ba60e8848685730bfc824425986960d345bb421b8b5e0d241a580c3077107e61a3834d1d823acc2078ec8827b168c1d840e982d64052071c349069a04c4099807791062d2c46140618bf611bc429402f805e1204509402f81d214e4030833503f23b74071848100ee1abc363821b1e7603a429c81f90436018419a8edd01c6120403b86af0b9a00bc1ce40778a7204f42b28076843703a40fc8a19005e1d0a0fcc02f09020184074853920223e3c85b83ad03e7244413c8a5080ef14e409e86291fd60cd41a48076827b1ffc0fc826680ef07e42948edd027a01dc123866105da155a017c48100c218a422480e90a723fac02e834903e6133c26c84db0a3a14a43fc8a090bae3e3c0d781a9010a02040a8814102b2153c01780470ebe1e843e2818f04b2086c11084f31aee0d5c3b087a308ea18bc6f282a31c7e375212ccc0d1b0a09647f48dfd02f6272c13c88ec84b30b6c1718df105562edc71141f38902018431480e90a72427c80880c31e9a3b742af80e300ee091c12c82e903e509662408061213e3d342af90111dba038c31480c301d214e47f58077048e04f41a48c330c72118412c82b88c73427c8088f390a723fac1a489a7144a416433082f2890303a42c380e90c7228641e5806101d217442408f3b07391d0e1e585d08c7303a40309011216e1b2c2c38f968c5340148088bd28903120416b8084890328942c3899c83b70b147a24077869200548138077127d03a603080e9216e40447a282c5024503a6030805d01d2021405b84810bad03a603080e903b64042074c06101d2017450c85d7016e0b3c30fca33145609fc4824077827a01dc0ac8efc8baf40446b582688adb1abc24783d089030f3c50c42598bce0f62074c0e9143209641e7808487b314244aa439785fe083a04dc09b12d209e456c4077866a073c03b81b901fe02544b9425981d2076e1618edc81d3))))) (q (q (q (ReplayFast.packedGroup 6 0x10846d646178812102c6da43a5874a3732302c65906121a22003c605000d184e2378fbc8c1302540dc45e384be445a2e6c6110bf2178c2f285c50b9a1aba2fcc9530c21003e0e082fb0eea3e32002c00f000a027a2efc1e10cee19f42bd8527090d0a3e263828e8b97087c794459d81da16722cdc4fd20e11666284859888971d9c3c58ae0868b112c2cd8c07068916d610f86388b5f147c2a445a798160e2a2cec0410db1166e2258f2a8b33157c341824b0b21159e2b389fc8b0b18fc091457f838a24f22b3c9e313d50d4e2bb857f090d09ce0208352846702f40608118843708cc014826f0466084410d423390b200a44118273046600a4411827303420c5444b447588da34420b0c4a302c1086e4068029043609b423a419f87a6161c0cf86948acb140c2c8406580ca349225fc4bf031d155e04c85670489153e30384888a9b0304016416182c23c6c3a890d48a8f082c3478a188a83017407440a581a200d4052892e8a4311dc25d81a70e010f662908994800f001c1ec453f800e256a29cc007202d096e003825a8a6f001c29f44ed800e1612275c00709d90de6003837881bb001c06e44e9800e25ca273c0071fe91396003854089c7001c30d44df800e267a26ec0070bbd0596003816489af001c2d344d5800e401a05ac007016908e600382388233001c08c44cd800e3d9225fc0072001128600387f8893b001c7a14499800e3cda246c0071dc1122e0038ed8805b001c0164487800e13aa0c3c7530e9e1cf43a08186890319a42b7447989961fba23ac1a1062a207a235c49904e111a601e835288a3195c342444d808625c221fc505125902b636480ac880f010c30443ed88f20fb20f7c03b03dd100627e87188433140410c41998d860662000c00117810f7e0008c5687bb00045ae43ad800232a21d1c00119490e760008c36869b0004612434b80022f921a4c001171d0d1e0008cac867b000464343298002327a189c001195d0bde0008c7285bf000465042c5800e095c0148f9085730cac85242b5883e101a05cc0b907690a9e0e884bc84b31b0c7994233859a218a0d0c1a1056908960008c448437419c01441e58d4e1222056c483096d01f61fd80ea805321cc0f081e31c363fac80887ff04c601f405680210d4a3eac0d9869f09d200a40f080191f36086c1fd8317054e01fc244864503f102b67f5869f09d2135c27284df015a3eba03ec8731fd6078c0f0826303521a7c27484d709ca137c03e84bd015b0e3c12c407d90e6386c41188731fd61a7c0f181e104c606a470d87ff0d4a06bc25d846709361aa4408823303ca0bdc056884310fe185c45788a911120894250807d0fd10ad627484d709ca137c48d40ad90e6386c7f581e12022078c3ff8263014e06a435488110466135c00c869f0d4a06bc7718021036612ec274802909360fec153846703ca0bdc2c988bd1182212c46484a1015a0e6c2c7886a815b0ad415c883b107e213c42480ad10a10ae615c889110fa223c44988950656185c35a848c8573135c27282c50ad2164415c888711a2234c05688c4857309fc15c892511450ae60af8329037e12c432686b505721fcc3f6874d03461ee42268cb8858b43e4436886f10c221a4056c61701590ad615a90f910d50ad646684d709ca164413f892511390a9e354854684b343e448d42338d3e12ec10dc02109ae078400c8483090a441403f81f9902608bc42c419f897e16920c8cf47205a40c20c3c2df0569057628f822b1ef505562299004827b18d431d86ae826f170c2e589aa8227144c27a82170a6d03ae6c687f10a9e1592074c047010101de6aa8e7f02fa367a011c7991205001e330848109c6008c16a800680573ed40d787ea804700ac03b885b116a209401184dd041a3e3c1d6889b04da21d203bc2c5000d00ae3ae885a804f08d4126401b806e16ba003c00700ee00ac01180270036222c7af886481c7196436183131e1207340b48689054e0642003c8b9000e0e8c24f80e8800f120407583a3116e17ec27384d5000e18441a3833701c604dc16c82111d7629dc70f40e3874622dc2fd80e281d70e8c45b85fb06920d345a580e38746139c26a80070c2201dc1a680e31d8903a603b854c81c722b41ee854c811739ac2078e8880ef001c45580770cc20c5c07488b70116120432682fd01c6071c0e2880881c717ec3598401067212743a9849f0fc20574880407780ee2112056c22500fa067a045c259117101de12c88b9000e01dc25288aa80ef055400380ad106a01dc0e0874280ef02b4071839d02aa001c45d807705fe22dc359864d02be0ca409e8877090207e42c985950b32166c075874901163e8c38640eb800e055440282ff116e1acc326833d0fea19cc3fd82b90bf21b5c3db408b85fe057c3838749030e11ac7ec808b007203ac1198729022507e6359864d06521a643ab90d4827b19341948347069616743ef87d91f9a0ae2071c155000e086c2ab813d10ee209c13b88c6815b055403b88b70d6619340af8329000e06f407181f910ee0f7c45d843f0aae02b4413443f86920d2c1a683c9199e196c1d886970b263bd21efc4b108d107e600380e3037a086c24088bb21aa12c43aa81a30d221d7a0aac8b709ce135400382590c2217ec0bb840100560d1c00d834d03f23e1c0aa812c84b3096400388ab0a72) (q (ReplayFast.packedGroup 6 0x1034733429b8bf60a6a37fc7bd06020bec56346878e5e1a1a339cca30ce5044e3ed87d70ec61b541a88df51cda044c71546798cf2359c0bf8d2c8df704ec4f84679830205ec6d843119a7a37ac6bd8df5062237ea080c6791f9503f607e8100874b1bec1d284250dfd16766bd8fc51b311646284855b0cee1642188c17d0b3909462c7825104aa0c4460a43078aae0c1c60a47d989ea2dc2388ca5d132211b453046bf8d7e1a22199c3330e211f5673f8d6d02f636ea3e9cd7102f637123e7c5ab0cd51d463a88ea708163aa23e4c31504a91c3e288870e8f8f01741d5417382e630523e1c6a90f8505ce0b98c0087df0fbc17247c586022ada383ce6917fe37e20a5c14b17fe274c3838d868f871a942fa410583c60414836823b00591ef64f28a0105fa27b23dcc4d30b21065e3dc8925032d1d363de9084832f1d343dc8085032e28ec8358a128f7b15ac29f44d789ae0eda3ddc4cd04d10af60d382bc88eb1aec23a43cd879a02e23dcc74d010a1ede86780b70c311d3682280848e1f088460146c5a08a075c7e889088bbf16242ef40618d66018206ec1a101b91816115874c86a71c3c1a94273884609ca29ccfeb0a71096e24a825a8473125411c44a1892a1282060c0c1004105c605d817087db1b14302416787a6059a09cc13907d91c3e822821a892b386c10d400983e2002220fc3430e1d09be24a846a847b05b411e414b8296107c480414b9d663adc2128dae812b024404a814a84db09b4137827915051bfe20686ff1d610bd612882e304a908f60d0823d05e9040608081b88f6b2d6c7f886f48ce319c448e830105f628a2338c9c71252270a177c29505dd0a6e35b86710f8108f611e829b05e51ca639482b0891b2dd41174461891a11823d4c2fb15891e8604a82488df73e1c37d8ead07491e7e06d80d903711bae37586ae8897112c243479d9bf230347344613837a184a3ccc11b024e00b23caccfb17fe3452090c121022e00b2293c04511b204b2004c0090a4d03be6d08e8b1d0e355c73a840d01dd1e4e28486108efb26ac30846258c4a14aa3bac4cf09b618423afc051009e38b2318c0650c6206e23aec29509151cfe241847d089f0e3c25a8f89089d0ade098873f056d1d5e4a8896b131e24d23a8cebb1f5236aa15dc1b3057609a2173c09505cd1d36017900302b91d2604a82468e87140c30e894b0d0219ec4c4473d853e0aa4083473b87aa0a5a378c51d1efd0cc619886af1e5e1bc2396c11d0059191e27186468e5341b42224719859a429a09fc01d027d17ae2f58f748ae318542b847118c4e1aba0e9c94b03a6277a00fc01d003d0af614f82bc8e1b016c50a470b9a8a3f146b047078846109c70f46ff88460e9237dc3a5084e3e1a378c65d090d007e009801e8dd73fbc31284868dbb23844a8896b0afe24d207fc4b508ee03fa36cc6cb1371116e24484b508b606e2275c4eb12191b5e20884271add1b1e6968d37081e34c220fc41d083e106475d46a787b20dd2313c6270c46121a350c24304c91a662af8486827f009409f43038726038207fc1b909120c0c09f80ff08891a5e6aa8e7f1ce6367c0778e7a8d2b06a47f146758d121a8c339c52b0931137e6aa80d501a2345a0c6c1a1035e06a426f818c8cc3108474d465b8ab6121a00fc01f09d110fe352843f0d1117c64d585f105611946010806320211926281855f0c91193e010802f0181192e06b90b08c93164419a825f0a3e192214dc29b090d19262a2849d89c6127231dc22114ed18d633e89aa8c673d4c86b463188b20dca1e5c3cb06e1152602b90ec8a331264342449589d60d021ebc3bb01590ee6148871a8717099485343538a760d4a172c4eb09290a4601c86f70dda4232041c71b03cd0086031822d0106008402b83b90c660b9464d8291045a008404180570c66018c1dc801d0a0e0f5c318854885cb18cc116808505ca161c4cd42e5845a021401086330106018c02b83b90a0e055c11682d7073200742a58a07024614641c585d30d423bfc24882e48c6708b4041806300ae0ee43198909045a3412319c22d0106015c867463189b22d9a2cdc1d704d2166c853461b89fe41422cfc17d09f64332031c05b0a3e08ac03144c38bba130c2cf448191d23c84240460189f613fc6e845ef874225822eec0d500761bac2b9459f81aa023482785728b371b2c2e9457380762d6a238cad508e1158e3d184708927154c0db419b8aa6066a049c0970126052a225cf3107150f5e2c383d716ce1b1c2cf85d287af281c091858716cd0ee62b988d504d10bae3938297010909b6491895104da2412172c58704a20e6460a903b1801094e17282eb04a50e0e24983418ac60e2a010c021068202121bcc4eb09350d061e982e9024503be077817d0072112c37881148043020c010804700b6007c1eb88d50a7217bc0914083808e020c4cd80e9008e020c0ac904080c7011c04182d700c503062838341008e07741c683cd0772030404043418b46245211fc0311689083e25c84b7034e410a0eec66b128d05e61bc8e4082e308fc0b88fdb04cd018e283854a80bf018c02f81b880a713f401e85dd068203b42138f050b360e0c3ad8761037a34a40bc80e70fa6420c0ef8601026219343598675041e1f640ee80530e150e0e21383831eb2406a30bc51310310e961d286171b86) (ReplayFast.packedGroup 6 0xb34155908f057611dc3ba877d06ea1ac4808819506c3260c473887b11e618540988eee85770d8424480bf137e255c4c182bb11cd0a360d5800702b2017403f8017008a133c2298197044e0b04166828d08ee0e944ac44cf89122f4c3a58ccf09b640621cbc4c31b710ace35286a905420aca16bc2a9113e19c20d5c1ab052e0f540d5c1ab072e001a0d5c007032e0b540d542bb91e61e0a0d5c007032e089c15d805d0b1e0b04166904b00fe005c02282d71516017431485d7202206cc548852503561dd216bca8b051b175c808894f05190aee15d82d7000e0aec16a81968577001c15d839785a600ba15dc0070792427c26d8cab0b1a017403f8045032e089c108858f12720aec15582a30c220ffc545824d046a0b1a188c4a3072d0b1e2b38311104e29dc27a87eb1c9a167407688148577001c02e807f008a065c160909f09b6005c545828d805608d4125828c82ab0b345454029805222cc13a889680db00d4036412f80562dd2082c2290b5d030e097898480573d3401540bf92ea02fc0618372805720cc50c84cf218d001e524800700560414830857d0c8a092c0aa8ed51262190a082c00700561914082824b126225f4132892515150416003802b0c8a3d4c0828931058d04167a9800700561914233858f0246266c160829b0db900ae01580070a0615f481c81230a8a136c18e81cd049a3b5411c808a80572924003802b049632ac04d82d51956028e28189a3058d00ae7a9809b05aa001c2c78f530a06048c4d1854512fa084426d851d020a0a8c39b83ff055a2a2c01585670622028c3ca875f1e4d04167a98a8b000e140c2a284db0b1e048c4be89a31ea6086c13287bb057608d405f86f10ace0b4c1608707020a0e9a246c4772031110e0d484bc858f25f41328a8a85372a2c11a856684fb087c53b41ff82fe060469741e78cee19f44c44007924a001a0f0c9b704fa2632051c0a3103d049e162826281471fa40688a7719f5012e3948fa5102d00ce163848c800f292404d82d300660aac003403394922a2c04d81270b1e0784003822f040614fc0f881ff04020844125825705f20b5418e82a906160a7c323804b05360ffc22283f3005a0224019838f0e16035c06a881b1f8a338a019c0330886028c0f3881b01a234fa051c7130e361c9437680a31a9e1cd46af40a381a2028c4108d22888700cc10c8fc506ae206c3ad80d10e4a350c39a8d3a853714fc2c685690912187c31084eb0297191c0a5880b04fe2c6c565829a82972b744dd8443163d049e2c781e1000e08bc0f881ff0b1a15f409382a9088e052c30f46478eae238214dcee705361ea4221c98f156a09fc4a040079492026c003822e84bf11b44ab4155839a022a093c6c90c8d001e52480071515022e0c98f6f0f41001e00386910135001e10181ff0402163c0f082d501160ab4126850903e2157c12e8127090e001c2f3872f0c3d022e0ff820103c2022c1268235046e19c4394408b84be0b540ff8201042207c42c7861f049a049c045866110061e542218421081637d4733824102aa3992045c08b1ab23a4c6fd8d1b02aa03441208e708dbb110c36e425f8406163c0f0825f0fce001c12e824c8fcf07fc100810484bf0b540ff820103e2187c12f85090c220a8c15685e50fc61f9c49c85668fcf14243ebd0770e5d187e5698b0913622c2c557898f0fae42bc3fc425f8fe60934093c23504be049c2b3456d8ada1f9c251827f13fd0416082824c8137026c30f48238b7e25a2082c23703c60412385c70b1045049e093819488871e543f480d117fe34f2082c67100960ac40828442824f046c09384d4906b0a5484248139026187a419cf4d143212844a782628e17034438547c583fe08ba1f5c3eb0a7d1ea647589ad04fe26f20fcc97715ce09fc59841e183c207e22b3c5670f521f1416d82ff0acd20c656c8b1d060227e2415cdfd1bf218bc6ff48279bfa303473648259f8640ca411ccff181a347a2a6c0bd0a99207e69e8fc51aa5206621682a10be9205e5ea82b0902b3f145c68d988feb3a843918e3883cb079416c441f9bb238046f3841f1c111fce3fa87f290231264344480f82f635ca406c21909fe13d475f480b934a27ac56d8a0d1551202656e8a9704ea2c72402caeb166609fc4bd48039bfe29dc73747ff902e20523fdc47d06e51fe613f89628fef37ec7e28e6a8cc3198473647a98f522b72045c08b1d2d1fd63fa8415082e39ba3face91084239a23f9ce8b1d2e106c73547f180262a723f7ca771ca51fb616b81968fd736246bd8d99042e29da355c6a30d521aac37542c38586065a36bcdfb1af605f469e46c78d8e1b5c4158d688bd303444c04101820217a23f4cd1501a2354a26fc4df01aa035c6704609812218223f3c9ed15ce128c575456d91f225dc251897a8a2b291c28a8a611546294222ac4550ad91f9682289108fc31a8c29547bd8d960f4c25b426d84da1ef23efc6691d1d1ef684889048f73141c82b472d9286101237dc1d70db119e67e58486853b005477140fd81fa0a722b1c7610c5e158a338c12b0e59167633c8e6b0b3a05f46a9413b8ce223fc09d852f0df62af417f8af6883f144c20f44e189c21ee237fc6ff0f7a2bac17f8ab88fbb3e4c34447d795a62c3418089f4852305f4148413b8ce223fc297813a8e5f33cc5ff8e6b1b32))) (q (ReplayFast.packedGroup 6 0x13d427884ef1c490b0e3ef8e90856718bc2fe429f9e8233f41098d0a853715ec375429983ae429c19a86ae852f2954525857f13250a4e0a88196851b05640cb42718be218ac32d426f9dce262a132c39304c7161c003423d804a08f412442619d16393c7448e71068a38c204ac095023108de6768da5044635ea119c4950f7504be2b0812e84330b04161420f812e0e0a0ffc1e30d3107e610d9045116503fe24180fe83d31a7c21f41b58a0a17320d5d1092215062e13486a1035e3dda03bc0770fa906260eb86a1214d05ce23183fc82ab157c1498fd68297075c1c5412f84c23e0a08dc69d0d55044e27a85dc81d709fc57940a3814603a616a809a81b3016c07440b39cfa3a043178e848147026c169809b01b2163c0038393072202cc28582c11272028c02380c300fe0d7c02b85490ad203ac1258127151503ae1ff8211043609341588231151608d413487bb20da16b41f785670d2e403c08d80eb02961acc2518113162a09fc56b40a3800e02cc49c82c101b215f42c783930722142c2b4822f12fa04bc12580a2829723dc4fc83bd13e504be1588a8b049a08c42a284db066a08d4134906d035e125c33289890d62159c26f8112823737ec6ac8e971cee13fc2ee411381d623dc4a2831112cd036606c824b05f2089c059800705820c2c14f8a8b025e24e40f8858f0726086c28585690406080429f811306b6046c21481550bea1a6c352814a82ab1a74354814b926e12f208dc44107e626a426a41138436044c244862109d6052c4a641138226083c1d340d98166001c1c98227058207c406c824d032a163c14d411399ca191a03bc1ff00ed041e6e28ec908263b02059c0b30135037611983b681b7080426a40d989be191a059c2a1000e012410d850b18562a2c08e8431058a0b5c11c82010f8614e2014c4b70d2a12e2003c007005208b44cd81968053001c0148197059e00a43db809b00530b3400380d900e601e401482ad055602cc0e480dc816700a415582a3055a001c18080d9044e06ac2c78509049a157c0d0821107aa416452080db047602ca06dc48b020e41dc2f383f1090e1f3c13840d981b200a4155909881b3001c01482a305560ab41808509044e08442c78a8b049a08d4059c567058e0ffc3eb40538316062477f404b808a054403f4029800e0c0401480a10096163414f82a904960be4014869f05a60b340038301044e06ac2c78495099a42ac13180c3035212f413181af2156095c35282110ad20e3c24d86a90d4a17d42ec80b301b20ffc85a8aef00a5012e014869f00963ebc02589bf00521a9416680070602089c0d5858f071e24e47d582a102360284126858d03421a94354821104ae133411b85f5091603661fb8449129a036c07580d9093e2c5c2fd87f481b3359c06c8eb91d763a7c01d85fb0e1d03ae4b68add04fe2c7206dca7701b210841468e1081b3383c3918dde8187005c77440b3901a086470684f11c11014e029841f03d21c4c38d83751abe3a941488da880a729dc1a8875b0e4a1c7c40380530166030c5cc8dd30e6a376a061cded0f663502059cd7f0e6a35e2029cd491b0637bc7078bed00a5012e0148559059a0b040038301044e163c059858d00960284158824d034208442d684cd046a08dc2f9829909161ca41b0894c80970b4c1668301044e084402280a10542068435286a9099a0acc1ff8819009502ce00380290ab2163c2c6838f01660f5412682cd05820c0410880a1056206842d682350be61ca41d282e50dfe20140fc856d0fed02ce0d082d3060202cc03980db01b2217416b80a081670a8402281a10d4a1aa416982cd0602089c03f87f107fe02cc40c84cd014102ce1088a8b0097068435284cd0fc617642b3880310e2209c278862f022617fa014c15512720b4c16680070602089c0d5804b01d6092c132817301860e540da802920b219ac2be858d1eaa24ac34e80b30a56112a0daca410cd6122446d892b0c4a1a74059846504e20fd4014853e8187163c0d58007044e0c0416082cd05a6055402580eb049609940b9846700d2030a0b9c297151503ae0aa800705620684025822701d6001c12681550562068402582d3059a0b0411381ab1516412c2c682690e0608d40d7906d04dd03ae03c877f08b1012e003804b0496089c13280ea8187086c061844507b60fac0b940eb859a11aa025c38f0afa16340aa82d30582001c18082270356163c0d082b101d6012c312853f0be617b423284b3036a17c2025c04b091103ae12682b105a60b341608301044e111c075846b87aa2a2a075c269046a06cc83680eb08be1bfc1d3879c88b324ac0598835016905ce473898312ae23cc78e8fb082ab0aa41508007044e06ac0aa877f049a0f54335817287d718941f54155800e0b4c022807f003e05521bac7250e3e1cd47258b991c4d0d86343836114ee1d421b0c6c70d0e362c30b881c84df0e5423587e104dd0c0616a87ec852b15341db428d8e463792061c98311ce030c4ac85fb0d6611bc1b0425f9306097c47341ab800e06ac3e38857072906ae00381ab02b2065c113828d0efe01e42d0845308b20f541e790cf20b2217c05980b50e7a0934842829502e705cc1ca42bb86022764418428d800e06ac0ac819705aa0a342fb858d000e01740d5815900fe01148258197044e119c2c780690582) (q (ReplayFast.packedGroup 6 0x74c20a842302ee344c72d8e5d1b2e014e02281530e71000e6f980331c52081c729844d0e2e3c3c38d87630dda1c4c38f872504263f1402180831cc208246a88e5f0d5a074c20a84231c92396c72e8d9703c60264029856f06b6131c00181811ca203c404f800b03f6095c13a83070aae09441ea895e81e300cc7148df30426034413b8d13173207b472a4003889a1c6c37680430a02084c0018fe104ee002c0784053987e19bc2528e5100060344689804502a613b402987388413081c72980831cc237cc0198e29089a1c5c78785011cae1bd438d86ed0e261d9c38f82131aa205740528b5304ee344c1cf8b99216e3952103c0331c5237cc1098393071a35447318e571cbe076e47484fb0aa6023409e871306b61d9c8114083806638a46f9821300c6394c1c9838d1cc6354472b85bb0925018e0198e291be6084c53b40339be6018c7308221006616ec2df8e6306323962019cdf300c6398411084f50106076c7318393040e00ca0edc1db0412395c2a98df300c6398411081b71aa10826019838d040f396406a8d5083b737cc0318e61044213d4041cc771ca500ce6f980631cc2088427a80331a26020c73185bb040e394c20387150daa1b9472a81db005d081e0198d1300b6011c113808083b700cc1138d12810737cc0318e61044213d40418e53072639646a883910bba395a041c0631cc218ec6f9403380d2020c0318a491be639841208e5518221c5436a87171e1e1ccc11080331cc63c1c5d040339222076c12b80330b0e2a2a0edc285050216cc19140839be6018c73082411caa304438b873300d20884105852304ae00ac1408383066e398c4828df300c639841108a13215e3edc12589211ca1018e6f98d510076018c689821f010635440318d1301a237cc10f86e3040e076c72a42078f0e1bb41038e531aa2018c68980d11be6087c50c839f041239642618e570722398c2de83c28413081c7298d5100c6344c0688df3071a0fba103c06307e1019e033820683b70144516415d9aa20fbc6f9406382ba018c1f98e5282bb08ac0ae81970592018c72981db04f230cc3988d971cba181420e844704110fce53b8df287e3344c13e8df287df15cc72b43bd8722395a1bac27902a60212191c33701450c862a080c086330e4c3f742bf80f60afa0c9c60d0a9d038e19081951002038c1c78192841f0f2460041b1979a429a0c9c0e310022f4425a86c30642064c34583c9041d06be416835681c7038c1918bd106ea163c071413d80762d24831412f942e04bc35740e390022f4425a80e303620ef2071c80107aa086c18b88e517a21b0c0718439181e10cc1cd86830af6162476b813d0d520c64232854e81c706bc071832122110c6e241894c835f20041c98a1e81c70c6c40083d5179a038c5e884b5073615ec0d783bd8642064a0d7c1af0e920e9e13390a6827b10e433b86eb027a12221bac68d181e0e6a18cc60311b90c161ea804a85bb1b0428286770aea170431a867885a3141435784e50ef90afe0cb80e085330b34509429380f6065a13cc07b04e308b40cb40b58a0a17e203cc079016a24aa040c19700f60202106c503093a1872103c51d05b907de116829283a7102439041b587d2148425d86a321cd062631e81b482e70dd44c840ff84c61f42025c04b04ca0cd419789168097099402585c901fe0b4409140ff84ca012c2e48503020a0b5416681f712fa18742b2851b0d861abc32c818880fb0b3c1668084809701f407f81d30096056404282cd05aa12cc132821b0b1215ec0b9860d0cee122408d829882e7074c07f807d0096056404282cd018612cc4d38265043205cc103820d061e0622106c7dd0561081e83c82a92212007a0b9c1d301fe012c0ac8085059a0994853407d81fe074c0258159010a0b541328219043601f41c98159010a0b3406189a702e6081c1c784e103123e9424683fb074a244a103c9a720f2015c3d2417382b21c64042407d85560ab4103404b84ca0f4c6558987079232ac1c783d304ca074c1c9821b010a030c825822700fa012c0e684bf02d2062203ec1d3010a089c82583d304ca162430781a900fa08cc13485a90c060c3c0d5407d84ca0f4c65590a68097021411384e11296429c025850903fe1282025c94b213e138404282270186012c223818912263e9403e404ba096030c022804b09d204b402c870d0d5210f47d28172841341d413c8962840f12cc07f8509040e442c4a5847704e1074e07f82650fa209948408265077a0e9c15f8319060a252c1068209003a30ec0e943bd81fe08bc1de432b86560c9c55443eb93f223dc13f89ea877b09940eb8265077a204c18286a114150ef613283a685a30b4484043a79ea6420207fc5c30db1017e25a805f01fd0e2e1c58d330fa50e2e6d08d5702fa3a2a1bac37514c10a6e285800682e31a0433d829a805b05c401643838b760a121bcc4671efe1c421baca470afe29421b0cf8912960de20e7c6851f0a19ca09acab1136604d44d0410388a20d04342407b949201ec0e783d51ea2040a1adc4fb1f4e23a2128c58f04a20e6a181c303000d0d464e289fb0a5e27e21a2ca5b148e294453089cd0ae2298a188c6070b12068424c86be85cb046c23242d782aa30a2081c2cf208a186204bc103012d0b1e351869b0b21025e04b84910b4d0ace27882b2858b) (ReplayFast.packedGroup 6 0x12d483286c30abe1a2417383930b1200240f184e303320aa4048844f074a0c6c18482cb00da30ea045d0090065020e045807920ca020c3a18483061e3db461d801512fd020e81a81a90d861624832855f03c607a410684db0a3a147c7e584d70cb21a84041408b8d8601e4832855f03c60f2425a80830c92022c3a48c3b01ba02ec05b86a50d4102de361858913123f2c17486070c6e11f439f81ff225a04fa045c5890cb20c3c4c48fcb0621020e832855f03c63f5c2d886591f96083203cccab0067435c004c73b0d220022012c0b7006609a2004c08b001230a42ab850b07aa0e52004c0070abe0e4c07084670106092c0978009057e078c07082b10172092401280788173078c11d875c8117163c0048fd707da42ea041c6910106092c1868fd6810707242af808a801314240048c290106001c82e873a801314242af81e30012180c24340098b1e142426d867d0cee002405c859905460b5a041c0830b32142461490650c060a8c19685df0316055205cc0b70465020e13280e0809f0d7c023872700fd00de2d583b10a3a14a405c868f009e00dc04190a700fa08ba041c68f0b5602e41d8851d009e3f4448b404f8b560ed40d483b10a3a02e4347804f1f72008c19d86cf0045013e2d583b10a3a3ee42d583b5017a0ec41b7851d0a5202e434784d9045e0b4c03f8b67008e001a01bc6c51415006e15a8106800b013c01b84f920560874289875b0f1a42c400d866d0e3e16dc0e1885303f9000e00280031b0d00166c3821f04420822001c2411b0e000c1c68db91b9a0e4c6e88d370226180409e40039b0e020c3008005040e33d46de8507000604146c8804f01ae172a041cdbd010630b40ef4083810636f20efc005040e33d400185070a8a14746db8051024608441c88d3703da36e2041c005040e33d42838003020a19140f58d910a8a0844027851d1b0e36dc04186010722077c0fa419b8146435a089c005040e33d42838003042208542d78d90800b34dc0028cf51b0e011c6e7820b00f6044c108821717b63642089c19b1b7a079c6dc8dcf0226361a105c19b1b7a079c6dc8dcf1b0e13d410985dc83cf0e446e88dcf1b0e08846e7819b1b7a16e46c384f511d206de49981b68337082c6c383931ba2066c47487130ece373c27a81e68337001467a82110526084a09ec08d11d204f40cd4213800a33d46c38dcf0422085c06c8d90827b154c09e84a306b507b6046803101a605746e441df874236e2002cd371b9e03440028dd1072601a40018dbd013f038441140058b7613bc068803100d2000c3da8db9071a03844b4400383da33d469b80d10062084c6e885b31b0e087c300892f0e261c6c38b80e70dda1ccc14282570b6a3f9c002809f099615446ca80890492091416d82f503be000a109c2131a6d090653b8db48427161c0f68cf501a21f92105c38d1b7107b610582071b9e361c27a82131a6e36d461187130ece09041c981ed1ba109061038dcf1b0e13d46de85d10bba0e446dc4213841629dc6c3420b840e438a104ccf51b9e081e6c381fb17fe36d20fdc279045a0c820fac391072e34da0f6c38d1b72079e2a9808d027a0d6c1c084a31b99051e3658146837701dc4e641738a8617242e384bd03ce05cc03181a5037640247e985c10a5a161c1a986231fda074a0b9c58705f2079c2819045043615dc31385c90b8e4024153806308ce150c0b941e78a0617242e384bd208a086c16080630b8214ec19881bb20123f4c2a1852d0b0e074e233851482bb1d9c369805107420a3c1b3415393de03ac47a412f82a610dc022852718560b5416682191f8e09541a2410b8a120b740f340f1a14640f2048c091025d03762af8609048d025610b879a80db04fc30440638b92294a01ac5c70a06411410d8f031f9614dc2a54033844e065a001cdf3000600ec6a84003806638a401a8e610a2637cc10b80031cb21f645ce4035806a01b472a4035806638a40318d13009e37cc10a80350006396404a8e5301ba01bc36f86e10da61c546108e570722398c4748d5081bb018c689800301ae396204ac06307e101b60198e2900c6344c0278df3042a000c72c806d1ca61404325406d8a3a01b40018e590a0e3b9482b83d70f7a1512031c06d000639640198e291be630fc13c80450436018c729850720a600843c2815d1cc607d472480c100ba025403f40c18436011406e80c3052901b66cb80c107fe01b4689827920a6394c20e87311cb901b60198e291be608543f78e5f1b2e03c472b8343006638a40278df3042a030401f80031cb207646a880d3011a05f404e86e70dd21b44370810b00d903c60198e291be608540018e59072235447318e5f01a6167a060c0331c5237cc10980c11f8a394a060c0c11b2e03c413c805d154903c60198e291be6084c0018e591a26035c0788e571aa215cc376871b208d03c60198e291be6084c6a883911cc623a4078871a818337cc6cb803f000639640198e291caa01541098fc51ca6030427d8e6302ba344c06b806f0dbe1b4c61083bc82bb00cc7148df30426000c72c802107220e7c6a884c31cad03066f980031cb239540198e2904263f1472980550106344c11680c081e335441488e5e8107035c7944003806638a46f98213040e394c280844d1f8a1c6c37687630006398c1c78d5102ba395c72f813d01a2)))) (q (q (ReplayFast.packedGroup 6 0x9640cc868a810f115c229813d010e079c1b6834103e60e6202fc247002a1834771401b840e017c1ff81fd1f8e086c50d86c3016e0f4c1e483931dc61a343428519002a194c50b80ad1a1a05547e38a1b00be081c05b83d307fe07f4361821b0726146434686851dc6005450b80ad00360f240e78d0d0406420200dc20701c6026402f83ff03fa02dc82b83930d1a1b0c3428ee3002a285c1c68b77002e0c3c0ba801b096a3f1c1e481eb0056343205bc20703fa3f1c50d86c3097a06a405b83910d0a035441c859a81ab02dc1c88ca30d8612f40d4805f07fe07f41db829d020502de7e38a1b040e0e642c190d6815b075c1d34099840e017c1ff86c301320e4c1c883c5015a075c0f140ad80be0ffc0fe8c348133017c1ff81fd0d8611446518c3503c5006e083801b1052000a02fc05f206e04cc1e98a1b1f8e081c489405f8d86017c1c980ad016e081c0fe8fc71436420434286530caa1a34187821b0a32328c853820301a9017e04c86c3097a06a405680b7040e286c7e381d7214e017c13340998d8612f40d480ad016e081c0fe8fc70436286c34686850a320c3c32a81ff048e02641cc40b787a60812056c2010d86081c0fe8fc70436286c05b80ad0726146429e9080815b02dc7e38a1b015a253205bc52d0412081c7e380e3143602dc0fe86c303be196410581a703a612ea106c3c90886135a0ffc1ff214d082e0fe8209040e3f1c50d85450a3a1b0c0ef86590a5a038c05b83790a2908260fe8209040e3f1c50d82c1210108267e3821b0d86160c1e982050d1a3e1428c84bd0a3e0af2103c58f12750816886878884031b0c88685830d2507fe2d68266837f27340e081bf121d041e00d81070006102c6df41fd9f8e141c2c4850d0d1a286c83e831f21ad06661a08398827b066409e40fd833203f2085c1990215024e0cc8092806b066401a41f583320b420c4c1990311035e0cc80d6817f066405f41f383320b1a0f6c1990f3d07ae0cc863083d306643534065833201920f3c19907b104de0cc813683c706641e841df833226220eac199135507260cc8f78837306640dc41b784220a3205ac63d085602d20d6c70107d206b20b6c4e72141036e21a8fd481ab274411940d396e214ca04fc0db0a710256023816c806702546d28d7b039236640198da71a56027c67680210c9e0e7c12a8211045619444748d890e261c943b386ad16a6035204fcd7b0066369c497871b0dda00cc6d3809f1b3e35ec3e5800b09f6034c794821f1af5027e6bd821f1b4607246cc80331b4e06dc6bd40959af607246cc80331b4e14b404a82371b46027c6cf8d2b036f076c1c68d9c813f35ec04a8ced182214b404a82370066369c6768d7b0b721c5436a8369098e18e204acd2b0066369c0ea8d9f0b7235ec27d803b012a08440db8ed2812b07546cf8d7b0392366404f80331b4e150406c8d9b012a36220eacd7b0392366404f80331b4e0e346958d9d1b46076c108821701b236220e4c0331b4e34ac3668d7a82bb068424382490cba08f204fc0bd013e36646bd815d1b4a09e413e8cec82bb35ec04f863b1b3103566c985571b39027e8228a5f013e367c0198da70b76369413c8ced1a560e346ce80a51af5027e82280331b4e16f452f406f8776027a019c0331ea60e4c03781d51ea202e2037c0330722367469583931b3e0354285806f19da013c02e85490bde366a037c0331a560e446ce808d0726367c06a8f53006208fc37386e90dc21e041e083c712a205741cf85bf04f6366c6d2806f009a3dca019c0330b0e075c01990451ea605240b986d880673d4c003803303ae435c7d080b88067001c7a98032824f080409341bda0ae134c1fc40b7816e23cc13741b584c609520ccc335065e02e20c2c1851399064e061812c831715341d9411b823611820c2c1851b4e34d40c08dca830b06140bf817b1ae906166ae817d1d2901ae37c86ef02220044035809c82e305c40bf817d1ab505c64078e928037006c15a8425081a3b0a0b6c05d0101055628f84a0829307cc509413f89b6252209ec4870932156c3454091866e024209ac6c308a104be0238fde822711dc0da410582da0bba080c279010903862c0829a8013411400440dd8ffe1c2206bc4550bd502fe33f81008177147439640b980da411405c80bd217502e6036904521760c740368091208a42ec05c831f15b902e605c806d208a42ec0488ad90d6a01ec4d289eb037a2a0c2cb861915b60f3c8678ad1014e12c418582c1156e4324554409180da411485d80bb0122119c39d40bda08a02fc12a40bba08a448c18e80be812301b48228619017a202403d8091017240840e280bb21be1f040c28753215a1bf403d873b149211dc03482c1026a052205fc009049902f6036904505da42ea05dc06d208a0aec40440b980da411416a86188123265c13a89b681171b2c041c5d502e6174a03cc5d50096173a036c91704da067c545405f80be075c2c490650012078c0b8863280bf075c361858900f241942af81e300be09147eb8659066601b425a808a80bf162403c906503c602e404584b50106097402f8659093230ec102806c80bf022c1c986c30b1201e4832855f03c61a24357833301220b9c02f845a810702e405f80830d8616240f18243061e19d205cc19300f102de0de81bf0382237a048c0790116) (q (ReplayFast.packedGroup 6 0x19a407d83df0862021c16f8417016e1ee41d6408789623b9407383ad012e0f72033caf50745006e033801b0006022404340a589620f2457c4089807a13dc1ab87610f5a27043b2871d1f3a2fba00dc067010e000c04480d9071a006c08480a48037000c0438067011203641c68c9113821ebc3ed87ad0f9a19a406f8bbd08621ee400d8c95191a11e415940a597c232445de89c1014a1d6206fc08900ce021c00180df19122fe43c787ab1382324206fc38d01b3000c04380d90112314c03380870016000c25884af18be19a44e087ad0f9a2cfc60e820f026a0e1459683e91649036662c8af518bd014602889c08113019c001808709622d4c3bc87ad13822fbc25880de80cf021c00184b101b2019c578808918bd037e5a98b890ef502b625884af0a2d019e06f80d90006021c27b8c5f00ce00f41ac8cb502022d84029800b18be000c89181d7015a0e6a080c03d169a0d54648875b00ca1b4c04c8c7881bf036404384b101132fbc7ce87130ece2d4c04440d987fe000c04384f7096219a4210840b084a036400d8c59071a2a6464440d9882e108433484f70962316c1c68a991919006e04380030cd213dc258801b01b204041c680de820312c41c6905709a60fe454c8c6e81b3002c62780650735006e33484f701b22ed45ec86690076039c5a8892f190a006a073c4ad00a605dc2558051814a3e7200dc4b1095e014410f836b098e006a06cc38d0962036406fca991779036625887b901b22a645f040d9896200ec54c8c9500aa30246198b59012f323c60840878016000c25884ad010e319c04b83ff17ee33442128bcf071a1ee464c8cd7011a2cf41be40d5811a12c42568a87011d02de257862f08e20d8a04bc00b010e319c1c68c99016e141c66b8bf71846025c38940b7811a002c0438c67000612c4256837d0ef21e443d68bf919760dfc5e7808f19a1025e3b3814e810f002c00184fd007a025c662841b010e035c66b8c9901aa320405b8531197503560058003010e335c20d84af20361d6c3b086d30f4602642398b69028209c205bc4b1095a14741d4837115fa0fa457c4097800613f400580b71902035465d80651932037c06b406588a60ea41b98097096a019206ac00b0006103c5fc87910ec2100466840b7801602dc66b8003096212b42578cd1080210843ad87610da61eb404c836509522da4026817d04f241e45e740b7807a000c00580df01a902261c68c90810f106c05b40638722053c19e40358ed61ddc1c7814f18a5002e031800b000600d45c1814f0ef61c740f78bd8801700d400184fd169a039c01a808701b2000c5b7800b08422e6a005cb9b069212c425684af02021d6c3b086d30ece1e2c3d6837d06f62fe4253800b098e2e4c333836b01122e1a073c03500c6039c00141018e422dca073c30506920f7c16f84fd0836035a01ac035060a0cf2044c3f908a6136c1e584e0810f018c01a80d9000612b4044808718a6109c08340b7895e02da043c00301b200d40318089010e13c4080813d010e13c404481010215023e2568a8c811312c42568b831716109c7828b9b0eb61d8407387670f5a023c1be837b09522de4044855102fe091c5bf82db05c642745be4087820605540998b8317162e7c28185c91e0a2e6c3ad87610ece1eb4047808716f2199c614413382aa12b40998c53020f3c1464881070ec10556213813d884a317a099c10b09fa035a085c4ad029e30f462f410782fa2c9a081c349067a0f7c27e8101884e035a031c03500060e4c2858349067a0e8c256814f0ef21e443d68063000210945464063a0ae10c41ff8bf9065100d606c8003071e0d2401a839107bd00d601a83ad074610043b2871d18460d2a01ac55d095a04042b2806302e60e8c01a840108421d6c3b0878b0f5a2fe4254832902fa123c000842d14cd040633383a301f712b42008421105d0366001826307260d241c8833d01b20f74046814f1dee08fa06cc50b095a0d7c1ff814f07461de43c887ad17f212a4194817d0862000206bc14f0ee640ca06ad01b018b3c641b140b78ac6406a056c3ff081e019c20d8cb5197e03ec25980d6814b1c743d84087895a129a033c421084e2f22001cbfb0006336c189839318d60e3c5d28c9d0a022d32001cbfb0006021c635806719061b6c04c4067974a021c635800309f60c4c53b8b4d042a088c64e8c1900ce336204cc4b1095e293a043cba500060c4c1c680a51939000e5b5800304f233642dd82930422031c5d2803b09f63b4c38b8733050e0e0c12b809080072dac0438cd9013231ac5d284af19a629dc10881010282000c664841517c623f2001c3750de6000a04ccba506260e343278c9d19a608440ed4087974a0c4c0438c6b071a334c64e81db0422085c06c8c18810f1da454d40558a2212c4257821700aa3b4c642836a81071694041405f8c16180c11c402b8d060684085401785da005a00dc4fb0bc1005e361801707a6006c2c18fc7043613742e9401794363f1c4c3801b03fa3f1c50d86c3002e197c25d839303520aac34586550cb2017c05640179f8e286c00d86c3086a190406d84890026005400b86030556021c1e4839304b23fcc34587450caa196412380ad036603140158464810f006c21a81fd1f8e086c36184bd034a069c0d48087041a02642bd839105ca0d843a240998d86) (ReplayFast.packedGroup 6 0x1600081a28007016480e4001800200ec0218031002200d40524001807600e4021801b000212b4005800d000605f425487a70f5a1e2c3b0802f067e0e3c01c80431902019465d4003808612cc23380390082000400185f717720ea42aa885f071e01445d68bcf168600145e585050c7a147420285450a9611dc22b85c503e9003600d800100720104021800300a600345e5838f179e0cfc031875a801b006c000803d096212b4257817d09521e9c3d887ad0da61be43b0903309820dac0068114801700ec01c80410086000400d8bc9009a014463c800b199a019c369838f0eb60cfc6684051808612cc01c8003075201741d58bd31e2e1fec0f481d508ee0efc32b8610809b2d845f780010a02013401d801b104a0002026c0030c8200046088ccd0a0a268c2268c128077000401d804d0846104465f8cb500aa31e4028805319990146000804d084600ec65f8411196a015463c800300860ffc00d803d0c7a0624015805100ce1b4c3ad8f4a80cf000c04c80ad16c23fdc609404d80760104000800317922f1c2048bc300aa2ee40298bcb009a1e9c031c6d3013202b45a18ff717590156521803880a70004279801b007a03141aa404d800601040008bc900762f1c1ff8043069e12b40c486670956014c07280bf16262ea201dc041009a000201cc041000200e401d804d883a10545e4403b803600ec0a787670eb611a4000403b8072119c0208001003612b46488bbd009a05f425487ad0ec20f9201cc0410086006c0008003095a00e46488bbd191a05f4211803b09521eb43b08f99067e325464c863d0b9200ac05a40398082010c00d8001007a000c25684af029e1de43b387910f5a1d6c02a806300ce035c3908039098a0f84035863d0b9200ac05a8be680d7000400d80d709e60104666808f1795018e00d814f0ece1d6c020800107fe018c0358bcb09e62d32035c04300020d3c035800280c70ffc0218001069e000c2118063199a01ae0c4863d00560e6a031c00109e61e5a02ac0410002006c65f8bc70846023a026c041000201345de40318062010a029c041003605ec0c08bc880a301040008bcf08463342026c41d191900d6089869d0069004602184b1095e0042021c00117fe0d2a01cc039179d00ee2568c91177a2a4c644403999a2035464c40358d3606b2017c40d07c500461e48afa800300bc0088bb50036000401c8c5e800300040178034802300040178011006b07340c7816b006312c425683c915f9004600d84b107260e340218031002200d40be8cd10bd23242008c38d072612c45e48bcf177a053c3bc87ad007600cc01a8011014a12945d484fb1531004600183ff085e2f0c008804c80870e3400184ad00862d0c5e48bbd20aa2eec0a7803507fe2f0c3bc81810f2200cc079804d854a2eba021c38d0006010c82a803916c1010e00183ff085e00d40be8cb51922100c1f14011895a03cc3c78777071a053c5de4001805e006c1ef800100220e8c01cc17d006b12c425689f3199e27da008c1770036000401c8003032a24e4152830d06960e740ec80ed006a018c1c8877b067a1be43778343011a0444008809d00d6050402680c7218a0f7201ac01b068e0e647ce8f6d0e36425c1a6402f800600bc7fe83de805f12c4021801b000600d47fe80510962014c1cd802f0752155414f8a3080a7006c63384b107360ea40cf83d515fe25842dd80d118c603e45a8405180063ff45ec8051000614247fe80530b66172409b857903f2318c24384f50a1e2e14611405380a2000c7fe800680a312c4021c3c914b100d600180351ffa313a01ac003006a0f7c02883ad00860d8a028c0030876414c1ee809900871db43b587ad0eee018c1a383a300760abc112403b895a060433784aa806b010c01d80530ee21c74028803518cd014e25884af015a02641b28c0516a20134115804501010146021805103ee2d42028c043125e2f6201dc04318c60d8c3b58777029e314c028803b071e319a01dcc6309de2f6401d805518663012028c04318c60d8c3b58777029e314c36987bf0a222d441c78ba118cd010e7fe80028037006c5b78041855a000a00dc0411706006c1ff8b9b000612b413987610f5a12a40bf82ab16fd010600d83ff000610bc5c983e30f1e1ddc0208b8b06922b3c1c98ba280830e341a4401b8692000c5cd804300362e7c0c4863d0cce00ac5d18041002e2e0a020c4ad0846010427c885480372e6c00d8b8700a22e0c211800a80a30d2400184b120aa2d041c9838d16ae2e8c5c5876b0eee2b3a00dc0431736000c00d840d08462e4c5c185e708a61cac06d4043972e2e6c20c801b814a0d22005c0c51f31000e00d8b9b0036014c5b7800b1746010c0288003084a29ec1c68b8a80a7006c0298b9300162e8c0018af51735014e02980430036002c5d1805100060e345cd8a7b1715014e021801b00162e8c0288003095a2dcc0438b41071a2e6c5c584170cd22b3c5cb877900a61eb40bb84aa810f006c021805108621ee45cf800b17460e345c58acf06ba1dea021c01b1706000c00d8b9b0842021c0218b72810f000c27e801b00162e8c5cd81af1381019e60f8ace80a30d2400dc00b0006006c1a383a306960144000842502fa0ee43ac405180a20b7c33480fb07be019c1948431010e06f417b4051882e0142043c0670652))) (q (ReplayFast.packedGroup 6 0x247ab80b88007006c00f80071ffa24e400d80130022007c003858f04ca4024155824d000612dc25e806320ba036c0d281d5045e00542b585e280073ff40368fdd0ace00cc00183eb02e2137c0378076803f1f44009401b80360e4c804819a803703fc009c01f007600d400d8141062e00f40708007008200dc01f8ca71dc6415c1af85850f261dd415582cf002600a42f2813f06ee00ac3f180228057011c2b38d1d005600cc3848044808f0d4409d8cdd0dae037401980458ebe014a020c03d00360994393401b807a006c01fc0370c820994616401b807600fc284803d000e0e441d7801b086a0e4c15184892012079416c85471695006e01f8509007600f400383af07223ff401a8cab00960aac49c82a3096e12e434d81a505e6021400d856707d600cc077814319b900de01d8035006e028a01fc03b006a012c027803c806f001c1c99008806b411403d803d032e0c0a015c1230dae0d446fe402983a211fc0ad401b83c22382008c2290c7e141400d82ab055a0b4c1668041064a00fc01a802b006e0e4c1d780631272117405e802904be0e2c0084041800e18fc01f401182a6004447d403f80b200ac2b240398342204201bc51d00a100d628d80508063029c0ce87fd04d500be0098126804b11dc01a401f8b1e00f200ccf53062a00f200bc01700920aa40da4017825600940eb801f002e1b2c03c4017808a00f400f822f03e200dc0128017214e244c48c87c5005e005c00c8015002604240908799007206fc23782b6803f00dc0128017007a006400a80130a5a006c489891900620aa4160801f024200bc4e68039026218542378ef10c25009600b8025017100ee2c3803c805f00bc485403991ae264a012c76f00f6075c012403785aa00f2018c6bb0d722952017ca4504fe292a00fc1d7045a08a4078801f214d008600d8146803f0634134401d862a02f200bc2cd0079000e00f800308760654019801d0042005c02a82550422273401881710dae13ec82887170e2a3c3c36a85bb09f614d2001c02f02a200dc097801f086210dc00e8021002e065c001821108be095401c862d10561c447468e8f1d22355c74585bb090100e600b8255005e054401b812f003e10dc218800308be005c3468c3307fe0c04150871114e60b0c1304037805e007c21b873a805f00dc017873a806f00bc00e8021002e007c1ff804700d206847a980370ba2247c02082eb00761c9c11384b7209604bc014869d1c822b64473847512ad00de7a98017003e1a340178033003a008402383d308820e341ed819500aa09540188211044e27348538039006e1b5c12b82c50b7605bc01f828314e2058453640418066247c6fb8e851d0202cc01f8041099227a2017c017003e011c0ac81b71862016c86280c300ae10a401983ff00ba00bc01bcf5307a600dc12a8539214d01767a983bb04aa166a02dc159003a007c010801700d2411423b848307aa247c12a8a6f14d6264c23a8f5314a900761e4801c80733a646ad8e791d26076c6fe403784aa075a00ec3cf0342007c00e8485008e120c01b80c3025e0a5438180a0806f005c02a401d808e007404a89a903b9007601b801f034200e402d805d003a41142d1812f0181017600b825480b701d402e401d8072007400b891f14bd00e600b8255007200c42de81fb0ba2297a01bc047002e1524040825503ae0f34064401780b6005c1c883930a16007c02385490d1e15f40d08037017a093429f807f11c61d2c1c4815d0315016e00b83930a16007c02381a100420194393873b097212dc0338197025e412c06181a50d3a1a7c02d852b013e1d32032c017017a005c82e85870726013e80480a2802f0e4c285806520ba01ac8048017185201c4027805b029501c60d58009017101ae03580210df501ae032905d0a1601ac2d181aa80d7007c1c88393079a0ec4097847b006e1d2a033c73b009d01963de839320121cec86b4039832a06ea00fc065003e00e40238c2b20a601ec82280330342065c48f807304aa29a44c9810f02da2732032c3d5003f011c615806500fe09540eb807d003d01961808039008e3b8c2698c2b20aa05340ab815900ca0b4c04081c900ae0ac410c80fd21b6117c510838d01de094c87f406585a6025201cc0471856414c01c806502a2064a032d04500f6149c096825501ee03d416a8219059a07b448f90fd052e29ba01cc039023e065a01cc039023e000c023807f00ae30ac03281b90396448c0eb801e80cb011c08f803900fe016c8258c2b02d23b5489185a9059a06c201cc1a102ca40f200ec507009209e4829864f0042007410d801b0f0a00e2031c641086a1e4a02ec093023101462818050809b25ac58d827f15b500e6026803880b31364268805080ab095401e4053807e3c9403840518a96006c2a2404d87620ed405d81390a9900e628391151f5a151200ec7b91dca086c2838021003a0e1c3c2803905e20302021c15f000a1d1c1704041844213d4069403d807a3d5c79a8a5f21e200f60a4904521a500260048fa080770f5c8074039808a05e408d805d09d9007600a801d012601fa018c255032a0612017ce7f1d0a39ec6fb803f005d006e2a1801a805f186c38d86f70e261e2c2ed83e709463c0200fc01f122d006e36583d30105004607588ee8003000415c400d80024132005c0010289) (q (ReplayFast.packedGroup 4 0x1c559804d0eaa1d3c0988615131e15fc3a0800d03e243942368593162200c4012800502c62c5200bc33705da435a00ac2fd05f62c7407189f8801f0cdc86b8091001e198c4a2400f801e25b4326833700360fac0af82fb002a001c4b486bd002e026c048832705820b548908935009a1d543a781310c2a1d0400290130019003e19b801b07d6057c17d8015000e005c4b490d701360244193831f05820b548908935001e1d540988187000a0a24053805f0561006e19b90d70006448a00bc337038a0704003831711ed003e8758337009a005c08490d701360244193821b0036007c00881c704fe2acc01083eb05f6057c007911f0eaa1c140c180cb000a0bb40988b1d000e1294092894c80430424071811f02522c7400380611299007e10d8091066e026c86b80170036013449a8945003e23dc071811f025225b4003894d05fa11bc2bf401f8436024419b809b21ae005c00d8945009a185487581c105f6447c3a9874f0dfa007c04f8117023a001c4a681310c25007e2c9869f0b5a00344b6831f04b6162c01c401b846a0c2c082802f0059005619b82d30135004e19b90d706160cdc048802721ad004655b827f1585002600182d50041001e4d289b704fe2382001c0030b0e000c822804b0006004c0eb808a8007000c1ea88db0d3e) (ReplayFast.packedGroup 3 0x83d50006084415f40038002000c34880b88007000400e82988003000c0008009007a1f2400080090172059c01e4001800a003c86b80030002448c4f54001800a003c0088aa901360b4c00380030172435c1278ab7002601341958951001a00040588adc800304c40e18211113202e417f819100160a2c0868001019a033c05480af01562b447b890110792089c67f400185fe19340af81310d72010c00082310b2a3d345684013801e03a2008c00f0582026a007c2cd003100360028ad9124a297a002c337001e004c008827f002e2c7432686b7002a071c04d8091064e0b4c16082d50672))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22740 : (runProg 6 (evenMask 217) (s22740,get4 s22740 0) p22740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h110 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z949,Z5177,Z949,Z949⟩,⟨Z2137,Z6250,Z2137,Z2137⟩,⟨(R Z2990 u26 26),(R Z7249 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4432 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5453,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2278,Z6595,Z2278,Z2278⟩,⟨Z3218,Z7715,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z449 65),Z4769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R (R Z5766 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z6759 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3451⟩,⟨⟨Z691,Z4896,Z691,Z691⟩,⟨(R Z1896 u38 38),(R Z6062 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2792,(R Z7047 u82 82),Z2792,Z2792⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z983 24),(R (R Z5212 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2153,Z6318,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z7290 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4548,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5496,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2355,Z6635,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7740,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4802,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1545 90),Z5817,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),Z6843,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u15 Z738 15),(R (R Z4981 u36 36) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1978,(R Z6094 u70 70),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z7123,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4144,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R Z5324 u22 22),Z1070,Z1070⟩,⟨(R Z2185 u110 110),Z6494,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u92 Z3113 92),Z7389,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z344 79),Z4650,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5667 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2509 49),Z6679,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R Z7833 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z565,Z4837,Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5955 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2686,(R (R Z6908 u70 70) u82 82),Z2686,Z2686⟩,Z3589⟩,⟨⟨(R u15 Z761 15),Z5061,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6143,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z2886,(R Z7159 u110 110),Z2886,Z2886⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4262 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R (R (R Z5380 u22 22) u36 36) u100 100),Z1171,Z1171⟩,⟨(R Z2238 u111 111),Z6558,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3165 127),Z7631,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4741 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1471,Z5729,Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R Z6720 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R (R Z4860 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6015 u110 110),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6994 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5101,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R Z6203 u82 82),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z7185 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3976,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z965,Z5192,Z965,Z965⟩,⟨Z2141,Z6263,Z2141,Z2141⟩,⟨(R u90 Z3007 90),(R Z7254 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z194,(R (R Z4474 u36 36) u100 100),Z194,Z194⟩,⟨Z1235,Z5461,Z1235,Z1235⟩,⟨(R Z2292 u100 100),Z6607,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3226 u110 110),(R Z7719 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z459,(R Z4784 u22 22),Z459,Z459⟩,⟨Z1530,(R (R Z5771 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2572 113),Z6768,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3460⟩,⟨⟨Z703,Z4906,Z703,Z703⟩,⟨(R u102 Z1901 102),(R Z6070 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),Z7057,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1005 92),Z5257,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2164,Z6338,Z2164,Z2164⟩,⟨(R u127 Z3063 127),Z7331,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4562 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5598 u36 36) u100 100),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6643,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3257 127),Z7753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4807,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5825,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨(R u79 Z744 79),Z5009,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2004,(R Z6103 u82 82),Z2004,Z2004⟩,⟨(R u127 Z2847 127),Z7129,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5346 u22 22),Z1075,Z1075⟩,⟨Z2189,(R Z6519 u110 110),Z2189,Z2189⟩,⟨Z3124,Z7422,Z3124,Z3124⟩⟩,⟨⟨Z354,Z4674,Z354,Z354⟩,⟨(R u92 Z1426 92),Z5693,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2515 49),Z6687,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7845 u110 110),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4842,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3596⟩,⟨⟨(R u79 Z786 79),(R Z5073 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z6155 u110 110),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z2897,(R Z7167 u110 110),Z2897,Z2897⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z4286 u22 22),Z141,Z141⟩,⟨(R Z1180 u88 88),(R Z5400 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2245,Z6566,Z2245,Z2245⟩,⟨Z3194,Z7692,Z3194,Z3194⟩⟩,⟨⟨Z406,Z4749,Z406,Z406⟩,⟨Z1482,Z5735,Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R Z6728 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3373⟩,⟨⟨(R u79 Z647 79),(R (R Z4865 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1789 u36 36),Z6023,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R Z7000 u70 70),Z2753,Z2753⟩,Z3644⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5136,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2110,(R Z6214 u82 82),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z7201 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5197 u22 22),Z970,Z970⟩,⟨Z2145,(R Z6278 u110 110),Z2145,Z2145⟩,⟨Z3012,(R Z7264 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z232 65),Z4494,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),(R (R Z5467 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2339,(R Z6615 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7726,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4789 u22 22) u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1535,(R (R Z5776 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4942 u22 22) u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1956 102),(R Z6078 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2801,Z7067,Z2801,Z2801⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4084 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5269 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,⟨(R Z3094 u28 28),(R Z7349 u110 110),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4572 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5611 u36 36) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6654,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7758,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),Z4826,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5844,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6895 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3546⟩,⟨⟨(R u79 Z749 79),(R (R Z5014 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2024 u111 111),Z6127,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2855,(R Z7133 u110 110),Z2855,Z2855⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5363 u22 22) u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2214,Z6538,Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z7587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4698,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5709 u36 36) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2526 113),(R Z6695 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨(R u92 Z605 92),(R (R Z4849 u36 36) u100 100),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5991,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R Z6970 u70 70),Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5085 u22 22),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2066,(R Z6170 u82 82),Z2066,Z2066⟩,⟨(R Z2908 u88 88),Z7172,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3817⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4328,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1189 24),(R Z5416 u22 22),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6574,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3199,(R Z7701 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z423 1),Z4755,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1495,Z5742,Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z6744 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨(R u79 Z658 79),Z4880,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1812 u100 100),(R (R Z6034 u70 70) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7027 u70 70) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3651⟩,⟨⟨Z917,Z5146,Z917,Z917⟩,⟨Z2116,(R Z6222 u82 82),Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R Z7224 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z976 24),(R Z5205 u22 22),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2149,Z6291,Z2149,Z2149⟩,⟨Z3042,(R Z7282 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4515 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1271 90),Z5485,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6623,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),Z7730,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z489,(R Z4797 u22 22),Z489,Z489⟩,⟨(R u90 Z1539 90),(R (R Z5782 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),Z6834,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R u15 Z730 15),Z4963,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R Z6086 u70 70) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u63 Z2820 63),Z7118,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5316 u22 22),Z1053,Z1053⟩,⟨Z2178,Z6430,Z2178,Z2178⟩,⟨(R u92 Z3106 92),Z7361,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4588 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1369 92),Z5656,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6666,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨(R u63 Z3269 63),(R Z7763 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4831,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1629 u28 28),Z5915,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2678,(R (R Z6901 u70 70) u82 82),Z2678,Z2678⟩,Z3561⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5019 u36 36) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2029 u111 111),Z6135,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2871,Z7151,Z2871,Z2871⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4214 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1130 24),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2224,Z6547,Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z7617,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z386,Z4736,Z386,Z386⟩,⟨(R u92 Z1445 92),(R (R Z5714 u36 36) u100 100),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2530 113),Z6707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩,⟨⟨(R u92 Z611 92),Z4854,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1737 u38 38),Z5999,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z6988 u70 70) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5092 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u112 Z2076 112),(R Z6195 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2912,(R Z7178 u82 82),Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨Z179,Z4360,Z179,Z179⟩,⟨(R u24 Z1199 24),Z5440,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2271,(R Z6587 u110 110),Z2271,Z2271⟩,⟨Z3210,Z7709,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z440 65),Z4761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5761 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z6751 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩,⟨⟨Z676,Z4886,Z676,Z676⟩,⟨Z1817,(R Z6043 u70 70),Z1817,Z1817⟩,⟨Z2783,(R Z7038 u82 82),Z2783,Z2783⟩,Z3666⟩,⟨⟨Z939,(R (R Z5154 u36 36) u100 100),Z939,Z939⟩,⟨Z2133,(R Z6230 u82 82),Z2133,Z2133⟩,⟨Z2966,(R Z7243 u82 82),Z2966,Z2966⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3934 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,Z5178,Z950,Z950⟩,⟨Z2138,Z6254,Z2138,Z2138⟩,⟨(R u90 Z2998 90),(R Z7251 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z191 u100 100),Z4444,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5454 u36 36) u100 100),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u112 Z2280 112),Z6599,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3221,Z7716,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z450 65),Z4773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5767 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3454⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨Z1897,(R Z6063 u70 70),Z1897,Z1897⟩,⟨(R u102 Z2793 102),(R (R Z7049 u82 82) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5219,Z986,Z986⟩,⟨Z2154,Z6322,Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R Z7291 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4550,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5506,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2358,(R Z6638 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7743,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z500,(R (R Z4803 u36 36) u100 100),Z500,Z500⟩,⟨Z1546,Z5818,Z1546,Z1546⟩,⟨(R u113 Z2633 113),(R Z6844 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩,⟨⟨(R u15 Z741 15),Z4991,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1996,(R Z6095 u70 70),Z1996,Z1996⟩,⟨(R u127 Z2840 127),(R Z7124 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1071,(R Z5326 u22 22),Z1071,Z1071⟩,⟨Z2186,Z6495,Z2186,Z2186⟩,⟨(R u92 Z3115 92),(R Z7392 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z346 79),Z4652,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5669 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2510 49),Z6682,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7836,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z580,Z4838,Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5959,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,(R (R Z6909 u70 70) u82 82),Z2691,Z2691⟩,Z3591⟩,⟨⟨(R u15 Z763 15),Z5062,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6147,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2888,Z7162,Z2888,Z2888⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4270 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5381 u22 22) u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2240 u111 111),Z6559,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3166 127),Z7632,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4743,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1478,Z5730,Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R Z6721 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3357⟩,⟨⟨(R u15 Z634 15),(R (R Z4861 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z6018,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6995 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5128 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,(R Z6206 u82 82),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R Z7186 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3980,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5193 u22 22),Z966,Z966⟩,⟨Z2142,Z6266,Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R Z7255 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4476 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,Z5462,Z1247,Z1247⟩,⟨Z2300,Z6610,Z2300,Z2300⟩,⟨(R Z3227 u110 110),(R Z7723 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z463,(R Z4786 u22 22),Z463,Z463⟩,⟨(R u90 Z1531 90),(R (R Z5772 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2573 113),Z6769,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3462⟩,⟨⟨Z709,Z4910,Z709,Z709⟩,⟨Z1923,(R Z6071 u70 70),Z1923,Z1923⟩,⟨Z2797,Z7058,Z2797,Z2797⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R (R Z5258 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2165,Z6342,Z2165,Z2165⟩,⟨Z3068,Z7343,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4564 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5605,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6646,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3259 127),Z7754,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4810,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5826,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6890 u70 70),Z2645,Z2645⟩,Z3525⟩,⟨⟨(R u79 Z745 79),Z5010,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,Z6106,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z7130,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4166,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1111,(R Z5349 u22 22),Z1111,Z1111⟩,⟨Z2191,Z6523,Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7444,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4676,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u92 Z1427 92),Z5699,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2518 49),(R Z6690 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z593,Z4843,Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u100 100),(R (R Z6914 u70 70) u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3602⟩,⟨⟨(R u79 Z787 79),(R Z5077 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z2059 102),Z6159,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2899,(R Z7168 u110 110),Z2899,Z2899⟩,Z3813⟩⟩,⟨⟨⟨Z146,(R Z4290 u22 22),Z146,Z146⟩,⟨Z1181,(R Z5405 u22 22),Z1181,Z1181⟩,⟨Z2246,Z6567,Z2246,Z2246⟩,⟨Z3195,(R Z7693 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z408 1),Z4750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,Z5737,Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6731 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z4866 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,Z6027,Z1791,Z1791⟩,⟨(R Z2774 u38 38),(R Z7017 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3645⟩,⟨⟨(R Z887 u22 22),(R (R Z5138 u36 36) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2112,(R Z6215 u82 82),Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z7216 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2146,(R Z6279 u110 110),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z7269 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4502,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2341,Z6618,Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7727 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4792 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1536,(R (R Z5777 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6817,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4949 u22 22),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u102 Z1962 102),(R Z6079 u70 70),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,Z7071,Z2806,Z2806⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5274 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2172,Z6418,Z2172,Z2172⟩,⟨(R Z3096 u28 28),Z7350,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4578 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,(R (R Z5614 u36 36) u100 100),Z1357,Z1357⟩,⟨(R u112 Z2497 112),Z6655,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R u63 Z3265 63),(R Z7759 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4827,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5851,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,(R Z6896 u70 70),Z2669,Z2669⟩,Z3547⟩,⟨⟨(R u79 Z751 79),(R (R Z5015 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u111 111),Z6130,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2859,Z7134,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4190 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z5366 u22 22),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2217,Z6539,Z2217,Z2217⟩,⟨(R u127 Z3151 127),Z7596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,Z4726,Z366,Z366⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5710 u36 36) u100 100),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2527 113),(R Z6699 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨Z606,Z4851,Z606,Z606⟩,⟨(R (R Z1734 u36 36) u38 38),Z5994,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6982 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨(R u79 Z792 79),Z5089,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z6174 u82 82),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R Z2909 u88 88),(R Z7173 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3823⟩⟩,⟨⟨⟨Z173,(R (R Z4330 u36 36) u100 100),Z173,Z173⟩,⟨(R u24 Z1190 24),(R Z5417 u22 22),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6575,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3200,Z7705,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4756,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6745,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3415⟩,⟨⟨(R u79 Z660 79),Z4881,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R (R Z6035 u70 70) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7031 u70 70) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3661⟩,⟨⟨Z922,(R (R Z5149 u36 36) u100 100),Z922,Z922⟩,⟨Z2119,(R Z6223 u82 82),Z2119,Z2119⟩,⟨(R u113 Z2958 113),(R Z7226 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z977 24),(R Z5207 u22 22),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2150,Z6310,Z2150,Z2150⟩,⟨(R u127 Z3045 127),(R Z7284 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4516 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1280,Z5486,Z1280,Z1280⟩,⟨(R (R Z2345 u110 110) u111 111),Z6626,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3248 127),Z7731,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4798 u22 22),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1542,(R (R Z5786 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2622 113),(R Z6835 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u15 Z731 15),Z4964,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z6087 u70 70) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u63 Z2823 63),Z7119,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4138,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R (R (R Z5317 u22 22) u36 36) u100 100),Z1057,Z1057⟩,⟨Z2182,(R Z6434 u110 110),Z2182,Z2182⟩,⟨Z3109,Z7363,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),Z4624,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1375 92),Z5660,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6667,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z7765 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4832,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1656 u88 88),Z5943,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,(R (R Z6902 u70 70) u82 82),Z2680,Z2680⟩,Z3572⟩,⟨⟨Z758,(R (R Z5020 u36 36) u100 100),Z758,Z758⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u24 Z2872 24),(R Z7154 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4216 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R (R (R Z5375 u22 22) u36 36) u100 100),Z1155,Z1155⟩,⟨Z2225,Z6551,Z2225,Z2225⟩,⟨(R u127 Z3162 127),Z7622,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z397,Z4738,Z397,Z397⟩,⟨Z1447,(R (R Z5715 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6711,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩,⟨⟨Z613,Z4856,Z613,Z613⟩,⟨(R u102 Z1756 102),Z6002,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2731 113),(R Z6989 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5097,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6198 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7180 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩,⟨⟨⟨Z184,Z4364,Z184,Z184⟩,⟨(R u24 Z1200 24),Z5442,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2272,Z6590,Z2272,Z2272⟩,⟨Z3212,Z7712,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z441 65),Z4765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R (R Z5762 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6753 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3432⟩,⟨⟨Z688,Z4888,Z688,Z688⟩,⟨(R Z1892 u38 38),(R Z6050 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7042 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3670⟩,⟨⟨Z940,(R (R Z5155 u36 36) u100 100),Z940,Z940⟩,⟨Z2134,(R Z6231 u82 82),Z2134,Z2134⟩,⟨Z2977,(R (R Z7244 u82 82) u110 110),Z2977,Z2977⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z5184,Z961,Z961⟩,⟨Z2139,Z6255,Z2139,Z2139⟩,⟨(R u90 Z3001 90),(R Z7252 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z192 u100 100),Z4452,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5457,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u112 Z2281 112),Z6602,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3224 u110 110),Z7717,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4774 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1527 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2569 113),(R Z6761 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩,⟨⟨Z694,Z4902,Z694,Z694⟩,⟨(R u102 Z1899 102),(R Z6066 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2794,(R Z7050 u82 82),Z2794,Z2794⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z989 24),Z5247,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2155,Z6323,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z7292 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4552,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1321 90),Z5507,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2367,(R Z6639 u110 110),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z7744 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4805,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1553,Z5822,Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6864,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨(R u79 Z742 79),(R (R Z5002 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,(R Z6099 u70 70),Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z7125,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5341 u22 22),Z1072,Z1072⟩,⟨(R Z2187 u110 110),Z6507,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3117 92),Z7395,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z349,Z4662,Z349,Z349⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5671 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2511 49),Z6683,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7839 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4839 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),(R (R Z6910 u70 70) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3593⟩,⟨⟨(R u15 Z764 15),(R (R Z5063 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6150,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2891,(R Z7163 u110 110),Z2891,Z2891⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4274 u22 22) u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R Z5394 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2241 u111 111),Z6562,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3175,Z7688,Z3175,Z3175⟩⟩,⟨⟨(R Z404 u88 88),Z4746,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z5731,Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R Z6726 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3359⟩,⟨⟨(R u79 Z645 79),(R (R Z4862 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1787 u36 36),Z6019,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6996 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5131,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R Z6207 u82 82),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R Z7187 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R Z5195 u22 22),Z967,Z967⟩,⟨Z2143,Z6270,Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R Z7256 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4484,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),Z5463,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z6611,Z2318,Z2318⟩,⟨(R Z3228 u110 110),Z7724,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z470,(R Z4787 u22 22),Z470,Z470⟩,⟨(R u90 Z1532 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2575 113),Z6774,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3463⟩,⟨⟨(R Z718 u70 70),(R (R Z4927 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1951 102),(R Z6074 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2798 102),Z7062,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1016 92),Z5265,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2166,Z6343,Z2166,Z2166⟩,⟨Z3071,Z7344,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4568 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5607,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6647,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7755 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z507,Z4811,Z507,Z507⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5827,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6891 u70 70),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R u79 Z747 79),Z5011,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,Z6107,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5353 u22 22) u36 36) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨(R u63 Z3128 63),Z7578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4682,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5706,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2524 49),(R Z6691 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u92 Z599 92),Z4847,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u100 100),(R Z6929 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3613⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 Z2060 102),Z6162,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2902,(R Z7169 u110 110),Z2902,Z2902⟩,Z3814⟩⟩,⟨⟨⟨Z162,(R Z4294 u22 22),Z162,Z162⟩,⟨(R u24 Z1187 24),(R Z5409 u22 22),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2252,Z6570,Z2252,Z2252⟩,⟨Z3196,Z7694,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R Z4752 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,Z5738,Z1493,Z1493⟩,⟨Z2541,Z6737,Z2541,Z2541⟩,Z3378⟩,⟨⟨(R u79 Z656 79),(R (R Z4867 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R Z6030 u70 70),Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7018 u70 70) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3647⟩,⟨⟨(R Z888 u26 26),Z5141,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2113,(R (R Z6217 u82 82) u110 110),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z7218 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5201 u22 22),Z973,Z973⟩,⟨Z2147,Z6286,Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R Z7271 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4510,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6619,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3239 63),(R Z7728 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4793 u22 22),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1537 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2608 49),Z6829,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3489⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4955,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z6082 u70 70),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u63 Z2814 63),Z7081,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4096,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5295,Z1051,Z1051⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z3100,Z7356,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4580 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u28 28),Z5651,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2498 112),(R Z6659 u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u63 Z3266 63),Z7760,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4828 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5855,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6899 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3553⟩,⟨⟨(R u79 Z752 79),(R (R Z5016 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2027 u111 111),Z6131,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u24 Z2866 24),Z7136,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5370 u22 22),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2218,Z6542,Z2218,Z2218⟩,⟨(R u127 Z3152 127),Z7604,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4733,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5711 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2528 113),Z6702,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3320⟩,⟨⟨(R u92 Z607 92),Z4852,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5995,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6985 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5090,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z6182 u82 82),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R Z2910 u88 88),(R Z7175 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨Z175,(R (R Z4332 u36 36) u100 100),Z175,Z175⟩,⟨(R u24 Z1191 24),Z5431,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2266 u36 36),Z6579,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3201,Z7707,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z5751,Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6747,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3417⟩,⟨⟨Z669,Z4882,Z669,Z669⟩,⟨(R Z1814 u100 100),(R Z6038 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,(R (R Z7032 u70 70) u110 110),Z2781,Z2781⟩,Z3663⟩,⟨⟨Z937,(R (R Z5150 u36 36) u100 100),Z937,Z937⟩,⟨Z2121,(R Z6226 u82 82),Z2121,Z2121⟩,⟨Z2961,(R Z7238 u82 82),Z2961,Z2961⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5210,Z980,Z980⟩,⟨Z2151,Z6311,Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4530,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1287,Z5487,Z1287,Z1287⟩,⟨(R Z2347 u111 111),Z6627,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3249 127),Z7736,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4800,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1543 90),(R (R Z5787 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u15 Z732 15),Z4965,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z6090 u70 70),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u63 Z2826 63),Z7120,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5320 u22 22),Z1058,Z1058⟩,⟨(R Z2183 u110 110),Z6442,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3111,Z7374,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z341 79),Z4626,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z6674 u110 110),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z7766,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4835,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,Z5947,Z1659,Z1659⟩,⟨Z2682,(R (R Z6906 u70 70) u82 82),Z2682,Z2682⟩,Z3575⟩,⟨⟨(R u15 Z759 15),Z5055,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,Z6139,Z2040,Z2040⟩,⟨(R u24 Z2875 24),Z7157,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4244,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R (R Z5376 u22 22) u36 36) u100 100),Z1167,Z1167⟩,⟨(R Z2236 u111 111),(R Z6554 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3163 127),Z7626,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4739,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1452,(R (R Z5716 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z6713 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3327⟩,⟨⟨Z618,Z4857,Z618,Z618⟩,⟨(R u102 Z1757 102),Z6003,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2732 113),(R Z6990 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5099,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R Z6199 u82 82),Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R Z7183 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨Z188,Z4422,Z188,Z188⟩,⟨(R u24 Z1201 24),Z5447,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u112 Z2274 112),Z6591,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3214,Z7713,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),Z4766,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R (R Z5763 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z6754 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩,⟨⟨Z689,Z4891,Z689,Z689⟩,⟨(R Z1893 u38 38),(R Z6051 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7043 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3686⟩,⟨⟨Z941,(R (R Z5156 u36 36) u100 100),Z941,Z941⟩,⟨Z2135,Z6234,Z2135,Z2135⟩,⟨Z2986,(R Z7245 u82 82),Z2986,Z2986⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z5191,Z964,Z964⟩,⟨Z2140,Z6262,Z2140,Z2140⟩,⟨(R u90 Z3004 90),(R (R Z7253 u82 82) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z193 u100 100),Z4458,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5458,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u112 Z2287 112),Z6603,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,Z7718,Z3225,Z3225⟩⟩,⟨⟨Z455,Z4781,Z455,Z455⟩,⟨Z1528,(R (R Z5769 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2570 113),(R Z6763 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3458⟩,⟨⟨Z695,Z4903,Z695,Z695⟩,⟨(R u102 Z1900 102),(R Z6067 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2795 102),(R Z7052 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1004 92),(R (R Z5248 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2156,Z6330,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7297,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R (R Z4560 u36 36) u100 100),Z300,Z300⟩,⟨(R u90 Z1324 90),Z5508,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6642,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),Z7748,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4806,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6878 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3519⟩,⟨⟨(R u79 Z743 79),Z5004,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,(R Z6102 u82 82),Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z7126,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R (R (R Z5342 u22 22) u36 36) u100 100),Z1074,Z1074⟩,⟨(R Z2188 u110 110),Z6514,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3118,Z7396,Z3118,Z3118⟩⟩,⟨⟨Z353,Z4664,Z353,Z353⟩,⟨(R u92 Z1425 92),Z5692,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2514 49),Z6686,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z7841,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4841,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2695,(R (R Z6912 u70 70) u82 82),Z2695,Z2695⟩,Z3595⟩,⟨⟨(R u15 Z766 15),Z5072,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6151,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z2896,Z7166,Z2896,Z2896⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R Z5398 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2242,Z6563,Z2242,Z2242⟩,⟨Z3177,Z7691,Z3177,Z3177⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4748,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1481,Z5733,Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R (R Z6727 u70 70) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R (R Z4863 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1788 u36 36),Z6022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6997 u70 70) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5135,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2108,(R Z6211 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z7192 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3986 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5196 u22 22),Z969,Z969⟩,⟨Z2144,Z6274,Z2144,Z2144⟩,⟨(R u90 Z3011 90),(R (R Z7261 u82 82) u110 110),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4486,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),(R (R Z5466 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R Z6614 u110 110),Z2338,Z2338⟩,⟨(R Z3229 u110 110),Z7725,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z472,(R Z4788 u22 22),Z472,Z472⟩,⟨(R u90 Z1533 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,(R Z6775 u110 110),Z2594,Z2594⟩,Z3465⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4941 u22 22),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u102 Z1953 102),(R Z6075 u70 70),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2799 102),Z7065,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3701⟩⟩,⟨⟨⟨Z35,Z4048,Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),Z5267,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2170,Z6410,Z2170,Z2170⟩,⟨Z3085,Z7348,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4570 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1333 90),(R (R Z5610 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6651,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7756,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4812,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5838,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,(R Z6894 u70 70),Z2665,Z2665⟩,Z3545⟩,⟨⟨(R u79 Z748 79),(R (R Z5013 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,Z6119,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z7132,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4170,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5360 u22 22),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2212,Z6535,Z2212,Z2212⟩,⟨(R u63 Z3138 63),(R Z7584 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u24 Z363 24),Z4688,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5707,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2525 113),(R Z6694 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z602,Z4848,Z602,Z602⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R Z2699 u100 100),(R Z6936 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3614⟩,⟨⟨(R u79 Z789 79),(R Z5083 u22 22),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u112 Z2065 112),Z6163,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2907 u88 88),Z7171,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3816⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4310 u22 22),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1188 24),(R Z5415 u22 22),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2258,Z6571,Z2258,Z2258⟩,⟨Z3197,Z7696,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),Z4753,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5740,Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6738,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),Z4877,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,(R Z6031 u70 70),Z1810,Z1810⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7026 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3649⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5145,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2115,(R (R Z6219 u82 82) u110 110),Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R (R Z7223 u82 82) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5202 u22 22),Z974,Z974⟩,⟨Z2148,Z6290,Z2148,Z2148⟩,⟨(R u63 Z3037 63),(R (R Z7279 u82 82) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4514 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6622,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),(R Z7729 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4796 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1538 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),Z6832,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z4956 u36 36) u100 100),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z6083 u70 70),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u63 Z2815 63),Z7106,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1052,(R Z5315 u22 22),Z1052,Z1052⟩,⟨Z2177,Z6423,Z2177,Z2177⟩,⟨Z3105,Z7359,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4584 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u28 28),(R (R Z5653 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z6663,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨(R u63 Z3268 63),Z7762,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4830,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,Z5856,Z1606,Z1606⟩,⟨(R Z2671 u36 36),(R Z6900 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3555⟩,⟨⟨(R u79 Z754 79),(R (R Z5018 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u111 111),Z6134,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2870,Z7144,Z2870,Z2870⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4212,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R Z5371 u22 22),Z1129,Z1129⟩,⟨Z2223,Z6543,Z2223,Z2223⟩,⟨(R u127 Z3153 127),Z7611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4735 u22 22),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z5712 u36 36) u100 100),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2529 113),Z6703,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3322⟩,⟨⟨(R u92 Z608 92),Z4853,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1736 u36 36),Z5998,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6987 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5091,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u102 Z2072 102),(R Z6194 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2911 u88 88),(R Z7177 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3843⟩⟩,⟨⟨⟨Z178,Z4344,Z178,Z178⟩,⟨(R u24 Z1192 24),Z5432,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u112 Z2269 112),(R Z6586 u110 110),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R Z7708 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4758 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,Z5752,Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6748 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨Z671,Z4884,Z671,Z671⟩,⟨(R Z1815 u100 100),(R Z6042 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2782 102),(R Z7037 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3665⟩,⟨⟨Z938,(R (R Z5152 u36 36) u100 100),Z938,Z938⟩,⟨Z2131,(R Z6227 u82 82),Z2131,Z2131⟩,⟨Z2965,(R Z7241 u82 82),Z2965,Z2965⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z982 24),Z5211,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2152,Z6314,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4544,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5491,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2354,Z6631,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z7737 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4801,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1544 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2624 113),Z6841,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩,⟨⟨(R u15 Z737 15),Z4980,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,(R Z6091 u70 70),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z7121,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5321 u22 22),Z1063,Z1063⟩,⟨(R Z2184 u110 110),Z6446,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u92 Z3112 92),Z7387,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z343 79),Z4628,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5662,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6675 u110 110),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨(R u127 Z3291 127),Z7767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z562,Z4836,Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,(R (R Z6907 u70 70) u82 82),Z2684,Z2684⟩,Z3578⟩,⟨⟨(R u15 Z760 15),(R Z5057 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6142,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u24 Z2878 24),Z7158,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R (R Z5379 u22 22) u36 36) u100 100),Z1168,Z1168⟩,⟨(R Z2237 u111 111),(R Z6555 u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7629 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4740,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1470,Z5726,Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3351⟩,⟨⟨(R u15 Z621 15),Z4858,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),Z6011,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6993 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5100,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R Z6202 u82 82),Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R (R Z7184 u82 82) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3857⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4430 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1202 24),Z5448,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u112 Z2275 112),Z6594,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3216,(R Z7714 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z447 65),(R Z4768 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z5765 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6757 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3437⟩,⟨⟨Z690,Z4893,Z690,Z690⟩,⟨(R Z1894 u38 38),(R Z6059 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7045 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3689⟩,⟨⟨Z948,Z5175,Z948,Z948⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨(R Z2989 u26 26),(R Z7247 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22740 ok22740)
