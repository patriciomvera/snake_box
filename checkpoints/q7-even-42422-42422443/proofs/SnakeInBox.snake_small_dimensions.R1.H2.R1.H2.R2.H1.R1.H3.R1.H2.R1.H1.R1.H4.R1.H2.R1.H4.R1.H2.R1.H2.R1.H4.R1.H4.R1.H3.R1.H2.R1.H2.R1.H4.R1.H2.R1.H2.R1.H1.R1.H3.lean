import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 6936804524210208047140) (lf 57349)) (node (lf 8117414155484147122316) (lf 837748699420786704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 116560447340598) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 122607492530226) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907719) (lf 3539321) (lf 7969822195638356869162) (lf 9731907719)) (node (lf 12282355879) (lf 83570400264216) (lf 12282355879) (lf 12282355879)) (node (lf 15906611397) (lf 1008919574282502222) (lf 15906611397) (lf 15906611397)) (node (lf 1675407238955417700) (lf 118753631862864) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5435957261) (lf 1008913529384468508) (lf 1062952873400860732) (lf 5435957261)) (node (lf 3154485265) (lf 819740901605031964) (lf 3154485265) (lf 3154485265)) (node (lf 121510330671253) (lf 972882532000006152) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345000124) (lf 8117414143935113560072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 119859854393408) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 7516717100) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1004406082002976804) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3227987) (lf 8117414159328276348964) (lf 1597575)) (node (lf 1269911) (lf 837748699823554576) (lf 1269911) (lf 1269911)) (node (lf 1745093) (lf 1135009369000771642) (lf 1745093) (lf 1745093)) (node (lf 16040943819) (lf 1004421476508172344) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 878285499884830736) (lf 6936804531906789441586) (lf 2885902347)) (node (lf 32438747488267) (lf 819738703118647320) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929432590) (lf 8265123247394833252438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926621122617) (lf 1099008064269221996) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10403094675) (lf 14228414508) (lf 7969939303522319876164) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 954876381169827868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 1004403881369075724) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056431) (lf 6125057699778824273932) (lf 2056431) (lf 2056431))) (node (node (lf 119309428007061) (lf 113260637323342) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 117655797940268) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 1004423674189283364) (lf 16980386013) (lf 16980386013)) (node (lf 3326245) (lf 7305739396888977145876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 1062939679261327396) (lf 9463472261)) (node (lf 4362346521) (lf 981901276663726096) (lf 4362346521) (lf 4362346521)) (node (lf 1630405) (lf 14227996736) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 1062954528037240892) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 107212048367632) (lf 882806687403638840) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 1008922874964869144) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470404365078690807826) (lf 122607895044152) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 6272631650169745866760) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891927830532) (lf 927848737299611694) (lf 1099008059235991632) (lf 1243008891927830532)) (node (lf 12685041829) (lf 85769960947740) (lf 12685041829) (lf 12685041829)) (node (lf 123709622509781) (lf 860278798225293332) (lf 123709622509781) (lf 123709622509781)) (node (lf 8657969249) (lf 6936741460621285212172) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 117660831318102) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 927837185984954414) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 105014501179430) (lf 1827023) (lf 1827023)) (node (lf 3227955) (lf 9002902902068126203924) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 8707691956389057855526) (lf 13355786375)) (node (lf 1351843) (lf 7600761203478323494936) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 138546787582016) (lf 14698537163) (lf 14698537163)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 107212585173016) (lf 8707836081472738623544) (lf 5301723143)) (node (lf 1433647) (lf 783712100156801052) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 860288693024784392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672121417788) (lf 6936777487219280986120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7822122132367603810436) (lf 107214598504502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 846777896962130068) (lf 1008906378532012076) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825608357357961242) (lf 972882532805312532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 8707709956493916209164) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 684626311150501904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900736126696767532) (lf 1008901981559586862) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876645) (lf 1004410480452206634) (lf 876645) (lf 876645)) (node (lf 3277117) (lf 8707610890496253411364) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 828752496758816804) (lf 90119)) (node (lf 516129) (lf 963849490866208784) (lf 516129) (lf 516129)) (node (lf 614467) (lf 8265123229802647207990) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 860290895269298232) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778629) (lf 3391869) (lf 7453331375972059414570) (lf 10268778629)) (node (lf 819750800901554310) (lf 783709902341521432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129757137682628) (lf 1135020364117508174) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980549845) (lf 129749620613200) (lf 16980549845) (lf 16980549845))) (node (node (lf 720655664502898824) (lf 95668450738220) (lf 8707836083671761879100) (lf 720655664502898824)) (node (lf 7583686673) (lf 7600896313666168111132) (lf 7583686673) (lf 7583686673)) (node (lf 8117540287063797563540) (lf 1062954524547579912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1056863) (lf 972852292208951304) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 13087146048) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 963883575726948396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890978005) (lf 891802892548751396) (lf 123709890978005) (lf 123709890978005)) (node (lf 3391773) (lf 6789149498030877360148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7969876235535350530084) (lf 1335443)) (node (lf 1237135) (lf 981863889644290064) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 8043744288718243676218) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 1098983324787834936) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 878297594512916496) (lf 882803388868755506) (lf 11476770955)) (node (lf 102816082649227) (lf 116558433615896) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1008923971792142422) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950812216) (lf 6936606350433440595976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 123156241842220) (lf 9003074065242245660740) (lf 14161207443)) (node (lf 12550824083) (lf 927827292662120476) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1004411577950584844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))) (node (node (lf 7969822190145161576596) (lf 119860995842138) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064487979) (lf 1135026961187029036) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832803997) (lf 1099000915631702052) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 7969822183543728963604) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 8117540260117842952228) (lf 13221601413)) (node (lf 6510092321) (lf 1135023663994601488) (lf 6510092321) (lf 6510092321)) (node (lf 1630345) (lf 1008923970718318656) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 107764957970500) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 107212584615960) (lf 8707746009480191049784) (lf 10537246859)) (node (lf 59927477723179) (lf 8265105198911463276568) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 860264503768612872) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 738665111048454152) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 95668451278894) (lf 10537312403) (lf 10537312403)) (node (lf 16443138213) (lf 116559909863468) (lf 16443138213) (lf 16443138213)) (node (lf 123709622509721) (lf 860288693830090772) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249042656) (lf 6936804511016068513804) (lf 17249042656) (lf 17249042656))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1008901980485582894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537232) (lf 1004418176765280294) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359031) (lf 990873288056635412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 8707709970787567370278) (lf 13355901063)) (node (lf 1315075282931302404) (lf 702645112269930520) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14698504331) (lf 116562057887822) (lf 14698504331) (lf 14698504331)) (node (lf 16443662547) (lf 1004418178912763974) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 107212853051420) (lf 7453367414664683094076) (lf 11745239183)) (node (lf 25841409253391) (lf 927827290380140572) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785989) (lf 846751503112175624) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067049149) (lf 7453313342881852227592) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 116560716128314) (lf 5838921751) (lf 5838921751)) (node (lf 1098981675118133396) (lf 102258876825644) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003542139083) (lf 1098983322371915796) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178765) (lf 972854491232206860) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 7600743184681767469072) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 837769590544482358) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 972882534281707562) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 7305676355290286866468) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 8707691955289546227748) (lf 1106053)) (node (lf 188431) (lf 783705504295010320) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1008906380142968886) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1004411580903374904) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187977) (lf 3383707) (lf 8707709972986590625834) (lf 1187977)) (node (lf 1515687) (lf 783709905562746904) (lf 1515687) (lf 1515687)) (node (lf 129757137633420) (lf 1008926177526284378) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662154376) (lf 100060054863916) (lf 7969885260326791331908) (lf 87970662154376)) (node (lf 7583834129) (lf 837755300651417628) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 1004384090159480844) (lf 1761367) (lf 1761367)) (node (lf 974943) (lf 8707836055084459556872) (lf 974943) (lf 974943))) (node (node (lf 84626873552489231146975240) (lf 138546787147840) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 117661971955756) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 105014366961700) (lf 139103053766869) (lf 139103053766869)) (node (lf 3408159) (lf 6789167512429386874900) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 7969885242734605287460) (lf 2483101701)) (node (lf 1826959) (lf 1134986279256588304) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 116562057609280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 891816086688284732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 927820693310300176) (lf 7231970454783723536440) (lf 11476885643)) (node (lf 1053944579064422562) (lf 83570400428056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412305) (lf 1135024762164019286) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615707) (lf 8707493781512778776584) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 8053424163) (lf 972888576092667978) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 116558702444572) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105473) (lf 7748371178268217606156) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 14228676720) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8053981228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 860288695038050342) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7231970434992514236436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 9003074047650059616292) (lf 1006706695)) (node (lf 10805780625) (lf 1008885488885170192) (lf 10805780625) (lf 10805780625)) (node (lf 1777801) (lf 1008926169741606976) (lf 1777801) (lf 1777801)) (node (lf 131407344681134) (lf 1004418178778546244) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10537246853) (lf 107212584779800) (lf 8707755016679445807160) (lf 10537246853)) (node (lf 7315234853) (lf 8265123213309972791320) (lf 7315234853) (lf 7315234853)) (node (lf 133604958691475) (lf 860277697908342792) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926889558125) (lf 6789149491433807593480) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537345173) (lf 100066497396790) (lf 10537345173) (lf 10537345173)) (node (lf 16443220153) (lf 95665565057068) (lf 16443220153) (lf 16443220153)) (node (lf 14564368537) (lf 882810540257738772) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 7969822179145682452492) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477269) (lf 123156241973344) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311931) (lf 1008922876441264174) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 1004423674323501094) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178809) (lf 8707836061681529323540) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 891803991053746214) (lf 13745036271623)) (node (lf 10773348923200854310916) (lf 819738698689380376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768011) (lf 8265105228598277226574) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315731) (lf 1099000917913403462) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 8707746011679214305340) (lf 11745222791)) (node (lf 131403384971431) (lf 85769423519772) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 1004411577682149384) (lf 134704470319253) (lf 134704470319253)) (node (lf 141304224653501) (lf 8707691939896383438856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429659287) (lf 107214866939962) (lf 14429659287) (lf 14429659287)) (node (lf 65424767508531) (lf 102262098051116) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 860280998322323492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 7969939272735994298380) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 702640709660016656) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 116560446881846) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1098983323848310826) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 7969759141945038684196) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 7453331372673524531236) (lf 1597573)) (node (lf 1319063) (lf 783705508053106704) (lf 1319063) (lf 1319063)) (node (lf 178125514752004) (lf 116560715317306) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040960235) (lf 122607895183416) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3539327) (lf 1062942977796210730) (lf 2885787659)) (node (lf 1515657) (lf 7896026202248525037592) (lf 1515657) (lf 1515657)) (node (lf 44535523106831) (lf 123159530373216) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577650871) (lf 1098997069152944216) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 4496818220) (lf 972885277557784644) (lf 5570224147)) (node (lf 1466419) (lf 1008892084880932892) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1004393985764278284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105583) (lf 7231790286609372577804) (lf 2105583) (lf 2105583))) (node (node (lf 119307280507029) (lf 963883580894396494) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405158271937331224) (lf 14228062252) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 139103053766813) (lf 1004418176631062564) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195173) (lf 9002776801278559600660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8707773020082839044132) (lf 4630618117)) (node (lf 2214830097) (lf 8265069165716397735952) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 113257214492736) (lf 14430101703) (lf 14430101703)) (node (lf 16980484331) (lf 103360469008444) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 7969840217733447778360) (lf 1155085)) (node (lf 3020251173) (lf 8265069170114444247064) (lf 3020251173) (lf 3020251173)) (node (lf 1513271052884099088) (lf 123153356292192) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980599019) (lf 6936642379230459625480) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 138551552344108) (lf 990907372917112912) (lf 10182728842672787832836)) (node (lf 12685090995) (lf 963856090218020892) (lf 12685090995) (lf 12685090995)) (node (lf 66526426882073) (lf 1098983321835044876) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067521) (lf 9002749775282748817420) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 954863188238057518) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 882810541465698342) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 7969840197942238478356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 6936777503711955402790) (lf 4765048839)) (node (lf 303139) (lf 1134986279256981520) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 123153356161088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 1004423676336767044) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 963877532842246168) (lf 1062950674377605176) (lf 5301739535)) (node (lf 33538124849165) (lf 1008889886931681304) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056162730178) (lf 860280996443275272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68726792364093) (lf 7231889363602151653384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312389) (lf 963870386754863158) (lf 10537312389) (lf 10537312389)) (node (lf 12684927125) (lf 927841584031383596) (lf 12684927125) (lf 12684927125)) (node (lf 51133398278171) (lf 105013293219860) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 7453331359479384997900) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 13087211632) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 8265105211006091182126) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 860288695306485802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 9002983976757023670310) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 116558433452056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 8265123242996786741326) (lf 13624713357) (lf 13624713357)) (node (lf 2007157) (lf 1004423676739420234) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 116561320050716) (lf 8117477222917199183932) (lf 1140973581)) (node (lf 1071961176664260750) (lf 783712101364776988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 74773166686216) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664395965) (lf 7453331357280361742344) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429642887) (lf 14227628096) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 14227603500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 860288694903832612) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 6272631656766815633428) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 8264843985735028801552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 100063074844726) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 882810542271004722) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 6936777502612443775012) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7231952429390097743908) (lf 90117)) (node (lf 8117414157133615890572) (lf 79169132527632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 8043744286519220420662) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1004418177570586674) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778631) (lf 3187075) (lf 8707691958588081111082) (lf 10268778631)) (node (lf 11745419399) (lf 83570937135128) (lf 11745419399) (lf 11745419399)) (node (lf 14832672909) (lf 9298167932724164952142) (lf 14832672909) (lf 14832672909)) (node (lf 139104664576213) (lf 122610042732624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957257) (lf 107212853608476) (lf 7969939299124273365052) (lf 5435957257)) (node (lf 7583686701) (lf 819740902141902876) (lf 7583686701) (lf 7583686701)) (node (lf 134705007206549) (lf 1004421473286946824) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513899808129212) (lf 8707709954294892953608) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48929945346069) (lf 123156241842240) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 8053588012) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 882810541331480612) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3424537) (lf 8707601874500905631764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3277139) (lf 8707709969688055742500) (lf 1204363)) (node (lf 1269903) (lf 927820693310537744) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 8265069188806141919290) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 990896933730746424) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 7231952437086679138354) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 837753097870065688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 981902374027870294) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305946681) (lf 5460866824533992112136) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 14228676652) (lf 8117540277710028996676) (lf 12013707411)) (node (lf 12550856883) (lf 7896134290838605381660) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 860290892316508172) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 6272631652368769122316) (lf 2056415) (lf 2056415))) (node (node (lf 119309428007049) (lf 113262784872526) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 1008926169741606956) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 1062954526426628132) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 7453313349478921994260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 1098968476817162276) (lf 10000343173)) (node (lf 6509830169) (lf 1008922874427998224) (lf 6509830169) (lf 6509830169)) (node (lf 13356277897) (lf 14228062272) (lf 13356277897) (lf 13356277897)) (node (lf 7449960527) (lf 1098983325056270396) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652997286160605188) (lf 1135014318145765392) (lf 7748515317645549535288) (lf 9887652997286160605188)) (node (lf 24741897609229) (lf 116558434009112) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512451469747699730) (lf 122608700391487) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 6789140484234552836104) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 116561320198190) (lf 9002984000946279481426) (lf 86321931657363)) (node (lf 12685041813) (lf 819750793317302316) (lf 12685041813) (lf 12685041813)) (node (lf 14564384981) (lf 1004393986301149204) (lf 14564384981) (lf 14564384981)) (node (lf 8657969217) (lf 7969759128750899150860) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 117660831383638) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 116559910010926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 91265841102886) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 7969903248337021779988) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 7231970444888118886438) (lf 11208351879)) (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 963886882314960974) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 909835982755938374) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 107212585238552) (lf 9002983986652628320312) (lf 5301985295)) (node (lf 3154468903) (lf 819740897712635932) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237843) (lf 828737104602660872) (lf 121510599237843) (lf 121510599237843)) (node (lf 114852675792886373586534460) (lf 801715505831755784) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 1098981675520901284) (lf 100063074762796) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357895706) (lf 1004421474092253204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 882782498147827724) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 6420151563962208682000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11658900734477227884572) (lf 1008901982096457774) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942181) (lf 891806191083634730) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 6789167521225479897124) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 7748461263454904713252) (lf 155655)) (node (lf 778273) (lf 1008885487811002384) (lf 778273) (lf 778273)) (node (lf 680003) (lf 981884782378696758) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1004406083345154104) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122437) (lf 3416479) (lf 846770193803214890) (lf 1122437)) (node (lf 12416508069) (lf 954858788715085848) (lf 12416508069) (lf 12416508069)) (node (lf 120959836651660) (lf 981902380738756694) (lf 120959836651660) (lf 120959836651660)) (node (lf 138554908754132) (lf 129757338239056) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 79724123619464) (lf 107214061027372) (lf 8707854098070271393852) (lf 79724123619464)) (node (lf 4362444817) (lf 954865386053386268) (lf 4362444817) (lf 4362444817)) (node (lf 9002984002601856041108) (lf 1062972116733624328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007735) (lf 990866690986868744) (lf 1007735) (lf 1007735))) (node (node (lf 48929945329673) (lf 10939727936) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 1008919572671741996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1004411579561197604) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 6936723450620822208532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8707745998485074772004) (lf 7158066364012550996100)) (node (lf 1564823) (lf 1008885487811166224) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 8265105217603160948794) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 1099000916973879352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 7969876243231931924530) (lf 13624254603)) (node (lf 129205167055019) (lf 963853888912883736) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1008923972329013334) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259286072) (lf 630578719991365640) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 123158389325868) (lf 1098987168514834502) (lf 12013756563)) (node (lf 16308986035) (lf 927827293198991388) (lf 16308986035) (lf 16308986035)) (node (lf 8191327264458147414166) (lf 76972189941772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958111) (lf 7305649320498383061004) (lf 1958111) (lf 1958111))) (node (node (lf 7969822186296669536392) (lf 119860996104282) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 67624059232307) (lf 123152819290156) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053717661) (lf 860280998456541222) (lf 139103053717661) (lf 139103053717661)) (node (lf 3309863) (lf 8117396136133673811988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 8707836070477622345764) (lf 13221666949)) (node (lf 10805813401) (lf 8043744265628499492880) (lf 10805813401) (lf 10805813401)) (node (lf 1777861) (lf 117655261069376) (lf 1777861) (lf 1777861)) (node (lf 16040943823) (lf 107758515519556) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 878301993096364056) (lf 9002893914660080746552) (lf 86321394720901)) (node (lf 59926403964941) (lf 963853890657894424) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 1004379691844468744) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732084845) (lf 7969732104954111623176) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117108525670547) (lf 107214061568046) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443138197) (lf 963865983540641836) (lf 16443138197) (lf 16443138197)) (node (lf 14564384921) (lf 1004403881905946644) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 119857707090010) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 95665028333614) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 972882534013272102) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424567) (lf 1098959680724140052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 9002857875967457067046) (lf 13356032135)) (node (lf 1315106069726666786) (lf 702645112806801432) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 129207314800843) (lf 116562057953358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 1004421477447696454) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 878297595318222876) (lf 882808886426894396) (lf 13892722831)) (node (lf 61026049810471) (lf 116558701887516) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 1004406080123928584) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224719085) (lf 828737103596027912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893331) (lf 116561320296506) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520786580) (lf 927843783054671916) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195149) (lf 990868890010124300) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 8264825971336519286800) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 954865387798216758) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1004421475568648234) (lf 942183) (lf 942183)) (node (lf 3506497) (lf 7453250307880231714852) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 9002839860469435924516) (lf 1138821)) (node (lf 778263) (lf 7895990169053459496976) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 100063612108854) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1004413779926663224) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253513) (lf 3408255) (lf 882798990822244394) (lf 1253513)) (node (lf 1368201) (lf 783709906099617816) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 119860995424346) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 1098993770618060882) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 107214597963820) (lf 909834882237677636) (lf 1204243)) (node (lf 1369129474180087824) (lf 9297996768450533867548) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 48934106587207) (lf 860277698176778252) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138689183988937637950) (lf 6051198665889813790732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054144109948558278664) (lf 138551552344128) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 119860995244076) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 90166329475108) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490079) (lf 6936741465019331723284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 8707755005684329529380) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 954876380364521488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 963883575726948416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824881924623630630956) (lf 1004411581171810364) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 7453331383668640809016) (lf 13624369291)) (node (lf 1053937981793255562) (lf 83570937298968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 1008926170815397978) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615675) (lf 6051198663690790535176) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 10939727916) (lf 990902974870585418) (lf 1220629)) (node (lf 133602945163411) (lf 1135023664799907868) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 1004421473555382284) (lf 1777753) (lf 1777753)) (node (lf 8658067577) (lf 7969732107153134878732) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 14228676728) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 138546787516460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 7305757411287486660628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 6789167522324991524902) (lf 2617319431)) (node (lf 15100813465) (lf 1008885489422041104) (lf 15100813465) (lf 15100813465)) (node (lf 118760544960648) (lf 119854284357696) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194641) (lf 972885284470063172) (lf 7584194641) (lf 7584194641))) (node (node (lf 702640716170477700) (lf 927848735823216664) (lf 7969903268128231079992) (lf 702640716170477700)) (node (lf 4094009357) (lf 981868289167409176) (lf 4094009357) (lf 4094009357)) (node (lf 133605361377491) (lf 1004392885984198664) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366109) (lf 6936723444023752441864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876933) (lf 107214598045750) (lf 10268876933) (lf 10268876933)) (node (lf 12416491669) (lf 1135002771930857516) (lf 12416491669) (lf 12416491669)) (node (lf 15101272217) (lf 1004410478975811604) (lf 15101272217) (lf 15101272217)) (node (lf 3285391) (lf 8707691942095406694412) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 123158389456992) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 116559910404142) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 1062954526560845862) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211577) (lf 9002983966861419020308) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9739988966106397196292) (lf 3342709) (lf 972868784883367974) (lf 9739988966106397196292)) (node (lf 1351813) (lf 837753097467297816) (lf 1351813) (lf 1351813)) (node (lf 8634058124478159274122) (lf 963883577471844430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 111057050402890) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 89620667170844) (lf 8117459208518689669180) (lf 13892706439)) (node (lf 131403384971407) (lf 85769960390684) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237829) (lf 909832137216704520) (lf 121510599237829) (lf 121510599237829)) (node (lf 141304224522429) (lf 9002839845076273135624) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 102262634922028) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1004396186398179364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 8117540246923703418892) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 702640711002193936) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 963870381587300406) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 860288695843356722) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 8117333094534983532580) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 846766895268331556) (lf 1138823)) (node (lf 1319055) (lf 819734301314039824) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 1008908577555349562) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 945860937456959544) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 14228676643) (lf 7969939289228668715050) (lf 5033271307)) (node (lf 101166211170440) (lf 8043600154838469885976) (lf 101166211170440) (lf 101166211170440)) (node (lf 61028197556295) (lf 1135030265627770976) (lf 61028197556295) (lf 61028197556295)) (node (lf 135805928128694) (lf 1099000919121363032) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5570256915) (lf 13086752812) (lf 990899676335702084) (lf 5570256915)) (node (lf 63225878470707) (lf 85769423683612) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215052822) (lf 860280996711710732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105567) (lf 666609716033650700) (lf 2105567) (lf 2105567))) (node (node (lf 119307817394325) (lf 963883583041880142) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405189058732695606) (lf 138552693194796) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101305045) (lf 972882533879054372) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 6789203541226405904404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 945846087204864036) (lf 2483200005)) (node (lf 4362346525) (lf 927820696129224720) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 113257751363648) (lf 13893165191) (lf 13893165191)) (node (lf 16913375466) (lf 122608163618876) (lf 16913375466) (lf 16913375466))) (node (node (lf 24740957921293) (lf 1008913528579162128) (lf 8117414170323392626744) (lf 24740957921293)) (node (lf 4094009387) (lf 927825093638864920) (lf 4094009387) (lf 4094009387)) (node (lf 1513271053890756624) (lf 1135030259722092640) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980599003) (lf 666607517010395144) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243008891927830546) (lf 878301994572759086) (lf 990910671452045392) (lf 1243008891927830546)) (node (lf 12416606373) (lf 8265123215508996046876) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769369) (lf 1099000914021089292) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034801) (lf 6936723446222775697420) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 1008923975214694486) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 8264961095818015064110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1004410480183771174) (lf 1843423) (lf 1843423)) (node (lf 3326257) (lf 8707709960891962720276) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 6936804525309719674918) (lf 9597689991)) (node (lf 319523) (lf 702645107706527768) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1135030259721961536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 1062957277017636932) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 981891931351760920) (lf 1098979471933440056) (lf 3154239499)) (node (lf 59927477723173) (lf 1008889887468552216) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 860285394489851912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 114852675792889672658419804) (lf 8117333079141820743688) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117108525670533) (lf 1008913531129298998) (lf 117108525670533) (lf 117108525670533)) (node (lf 16443220133) (lf 116560446799916) (lf 16443220133) (lf 16443220133)) (node (lf 67626206978123) (lf 81370236452884) (lf 67626206978123) (lf 67626206978123)) (node (lf 3350935) (lf 846753701128798220) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 138551552344176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 963865985285799982) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 1004403883382341674) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 6936723459416915230756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188963496839159814) (lf 3424633) (lf 6936777505910978658346) (lf 1188963496839159814)) (node (lf 10847144912193109418018) (lf 963853888912719896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906611403) (lf 981897975981359182) (lf 15906611403) (lf 15906611403)) (node (lf 68727597867123) (lf 115455096930384) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361898505) (lf 963877533110681628) (lf 8707773033276978577468) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 783712104586002460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 122604673957896) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104127525053) (lf 846751502105542664) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429905047) (lf 14228676672) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 117653516058668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1004403882979688484) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293461) (lf 6789140490831622602772) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 702640714223419408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 1135007169977516086) (lf 1564855) (lf 1564855)) (node (lf 133056612024482) (lf 1004410480989077554) (lf 133056612024482) (lf 133056612024482)) (node (lf 3342661) (lf 801730898994544676) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7305739405685070168100) (lf 155653)) (node (lf 270363) (lf 927820693310373904) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004421476105519154) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122439) (lf 3219847) (lf 7231970447087142141994) (lf 1122439)) (node (lf 12282290311) (lf 1134990677302935576) (lf 12282290311) (lf 12282290311)) (node (lf 15906414733) (lf 113257751642190) (lf 15906414733) (lf 15906414733)) (node (lf 16980549875) (lf 120952655151184) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417976457) (lf 107212853674012) (lf 8707809062073997606972) (lf 88520417976457)) (node (lf 4362461201) (lf 9297978754052024352796) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 990866691188293640) (lf 134704470204565) (lf 134704470204565)) (node (lf 9335178535360133824700) (lf 882780299124572168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143619751945) (lf 123158389325888) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 138546787123244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 1004410480049553444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3490073) (lf 9002749779680795328532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3293523) (lf 9002857874867945439268) (lf 1335435)) (node (lf 1564827) (lf 116557896744976) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 1008922877246570554) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 1062954527768805432) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 89619861700624) (lf 8117414167024857743410) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 7896044216647034552344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 981902374564741206) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515480) (lf 6051162634893771505672) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161191059) (lf 117660831105068) (lf 8707836088069808390212) (lf 14161191059)) (node (lf 12282388627) (lf 8043708243428550230044) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 882810539720867852) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 6789140486433576091660) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 1135020368882270286) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515673) (lf 119854284357676) (lf 1515673) (lf 1515673)) (node (lf 139103322218653) (lf 1062972118612672548) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211559) (lf 828743700665794580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 7969939285930133831716) (lf 10000375941)) (node (lf 4362346513) (lf 116557897138192) (lf 4362346513) (lf 4362346513)) (node (lf 1777863) (lf 138552693194816) (lf 1777863) (lf 1777863)) (node (lf 7449927759) (lf 1004411581708681284) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321394720907) (lf 878287699444989976) (lf 7969876246530466807864) (lf 86321394720907)) (node (lf 59926403964965) (lf 116558434074648) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668770955282) (lf 107764958093380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 6936714436824497684488) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 963877534318641198) (lf 9003074076237361938520) (lf 10268876947)) (node (lf 16443220147) (lf 837765192095219756) (lf 16443220147) (lf 16443220147)) (node (lf 119311441764505) (lf 860280997248581652) (lf 119311441764505) (lf 119311441764505)) (node (lf 8657838145) (lf 8707628891700623392780) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 963865983540789294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 122606687223846) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309875) (lf 9002920916466635718676) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7969840207837843128358) (lf 13355835527)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 981901280824475726) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 108858027147334) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 1135014318682636312) (lf 9003074058645175894072) (lf 9731956875)) (node (lf 3154436111) (lf 837755296490553372) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 1004403881100640264) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245805) (lf 6936804508817045258248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 102265520652346) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675520901268) (lf 100063611633708) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510733439179) (lf 1004423673115541524) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 7969876222341210996748) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 6715299469142098378768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 95665565597742) (lf 12685107357) (lf 12685107357)) (node (lf 827459) (lf 93464864358442) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 6936741473815424745508) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 7969822192339821985828) (lf 155659)) (node (lf 221207) (lf 79172353753104) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 9298140897932261146678) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 882810542673657912) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 3539325) (lf 7969840210036866383914) (lf 10268844169)) (node (lf 1368229) (lf 7895990173451506008088) (lf 1368229) (lf 1368229)) (node (lf 129755929673868) (lf 1008923978503028822) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 134155384815696) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170764) (lf 100059182366755) (lf 9003074060844199149628) (lf 87970662170764)) (node (lf 7583834157) (lf 8264979100320919928860) (lf 7583834157) (lf 7583834157)) (node (lf 9003002017000365523092) (lf 1099000913752653832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 1062924286098538504) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846101) (lf 13087211584) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 113257214492716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 909832139095752740) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522845) (lf 7969741118750436147220) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3490135) (lf 9002893903664964468772) (lf 872488965)) (node (lf 1826967) (lf 79172353916944) (lf 1826967) (lf 1826967)) (node (lf 56630151012359) (lf 963872582892437562) (lf 56630151012359) (lf 56630151012359)) (node (lf 1941613) (lf 882810542942093372) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 89619861864464) (lf 990889780731052082) (lf 11476787339)) (node (lf 129205167022219) (lf 981868287690801176) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 9298167937122211463254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 7969624018563054534664) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 10939662380) (lf 7969939304621831503942) (lf 14161240211)) (node (lf 16308920467) (lf 963886878959517724) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 122604942393356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958079) (lf 7453223273088327909388) (lf 1958079) (lf 1958079))) (node (node (lf 7969822190145161576584) (lf 123159530725472) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32439015923739) (lf 123153356161068) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 860285396503117862) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 8707691946493453205524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 9002983975657512042532) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 963849492611383312) (lf 10805813393) (lf 10805813393)) (node (lf 14564237449) (lf 117655797940288) (lf 14564237449) (lf 14564237449)) (node (lf 16040943791) (lf 122608700489796) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 878304192119652376) (lf 891813886658396216) (lf 9731940485)) (node (lf 4094009381) (lf 963853891194765336) (lf 4094009381) (lf 4094009381)) (node (lf 133605361361107) (lf 860268901815189512) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727732084829) (lf 8707601867903835865096) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14295408787) (lf 107214061633582) (lf 14295408787) (lf 14295408787)) (node (lf 12685090981) (lf 1008901980485435436) (lf 12685090981) (lf 12685090981)) (node (lf 15101272277) (lf 860290892853379092) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 7305739392490930634764) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 119859854639194) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 95665565204526) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 1004421475300212774) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506487) (lf 7969939277134040809492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 882796791798988838) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 1135023668155351118) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 1004423676470984774) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 7969876248729490063420) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 981870486713892892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785941) (lf 882810539452432392) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224719069) (lf 7969822176946659196936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 116560715268140) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 860278799299035172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 1062926485121794060) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 684626315713904656) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150198940) (lf 837769594302578742) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1004423674591936554) (lf 942187) (lf 942187)) (node (lf 3522881) (lf 765702101975515172) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 7231970443788607258660) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 8264925050528321617936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 1135007169977909302) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 105015709139000) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3441023) (lf 7969876238833885413418) (lf 1138699)) (node (lf 1515685) (lf 819738699360550936) (lf 1515685) (lf 1515685)) (node (lf 44535523139655) (lf 1135026967092887642) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 1004423677678944344) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 102265520603180) (lf 7969903274725300846660) (lf 3422724115)) (node (lf 1369155862459154448) (lf 927827290380304412) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 65426781003847) (lf 1004392886252634124) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107210772) (lf 116562058305614) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 123159530176556) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 122606553006116) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 7231889370199221420052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 909817290051633188) (lf 1409392645)) (node (lf 1318945) (lf 7896134284241535614992) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 981897974504865856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 909832140706365500) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 116561319952400) (lf 846777890384609336) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1134990677303099416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 1008926171352268890) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255135803) (lf 6272559592575707807752) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496403) (lf 8053612588) (lf 1098989367538090058) (lf 15944596496403)) (node (lf 133603213598867) (lf 8043744272225569259548) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 1004423672578670604) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658067569) (lf 8117306059743079727116) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 138552693776508) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 138546787581996) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 860290894061338662) (lf 778331) (lf 778331)) (node (lf 3309867) (lf 7453331363877431509012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 6936741474914936373286) (lf 4764803079)) (node (lf 15100813457) (lf 9298167898639304491024) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 119854821228608) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 1004421477313478724) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171471) (lf 116561320017944) (lf 972878680488017976) (lf 1171471)) (node (lf 7315365933) (lf 981868289704280088) (lf 7315365933) (lf 7315365933)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329366077) (lf 6789167505832317108232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108257235077) (lf 927848737836482614) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443187365) (lf 837769590141796396) (lf 16443187365) (lf 16443187365)) (node (lf 1008925627905638552) (lf 891817739512496148) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 7231970430594467725324) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 123158389522528) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 116559910469678) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942040) (lf 1098983323579875366) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277113) (lf 9003074038853966594068) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 7969939287029645459494) (lf 9739988966106397196292)) (node (lf 1368103) (lf 83567179038744) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 963883578008715342) (lf 14832722117) (lf 14832722117)) (node (lf 16309182643) (lf 122609103142986) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 107212853215260) (lf 8707755018878469062716) (lf 13892968591)) (node (lf 855780147877691534) (lf 1134992876326191132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 1004413776705437704) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664527069) (lf 7231970428395444469768) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 113262784528448) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258023) (lf 1135009369000722476) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 860285396368900132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 8707836057283482812428) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730837) (lf 7600761199080276983824) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 981884780365217846) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1004403883919212594) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 8707628904894762926116) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 7748479277853414228004) (lf 1204359)) (node (lf 1564833) (lf 819734304535265296) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 102262098100282) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1004418177973239864) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 123158389325859) (lf 8707836073776157229098) (lf 2885804043)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 14228062320) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393817) (lf 1062972122370768988) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5570453523) (lf 113260637044780) (lf 1062957271447371844) (lf 5570453523)) (node (lf 11289668611578869858322) (lf 85769960554524) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441748167) (lf 1004400582834143244) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 7969660049559096819724) (lf 2105535) (lf 2105535))) (node (node (lf 101715094446217) (lf 1008919577168183374) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405189058732695576) (lf 1008923970718318636) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 139103322218709) (lf 1004421475165995044) (lf 139103322218709) (lf 139103322218709)) (node (lf 3260709) (lf 6936804515414115024916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 972867685371740196) (lf 4630683653)) (node (lf 6509830173) (lf 9298086833846011674640) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 119860995244096) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 945860937725395004) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 89619862257680) (lf 8707709980683172020280) (lf 9887652990688889487364)) (node (lf 3020251149) (lf 927825094175735832) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 122606552866852) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 8707529810309797806088) (lf 16980598971) (lf 16980598971))) (node (node (lf 1243006692703223812) (lf 95668450885678) (lf 1062968266563715152) (lf 1243006692703223812)) (node (lf 12416606357) (lf 1008892085954936860) (lf 12416606357) (lf 12416606357)) (node (lf 1549291054346977304) (lf 860277698713649172) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8658034785) (lf 747674509326467084) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 1008923977362178134) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 837765192497971246) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 891817740720455718) (lf 1827035) (lf 1827035)) (node (lf 3162419) (lf 882786896194338836) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 828753596270444582) (lf 10134560903)) (node (lf 352291) (lf 6715317487938654404632) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 8053981248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 1062972120760156228) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 1008913529116033048) (lf 7969939296925250109496) (lf 5301723147)) (node (lf 59926403915789) (lf 9298167903037351002136) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1004400582565707784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792889672658419772) (lf 8707628889501600137224) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295474325) (lf 100066497790006) (lf 14295474325) (lf 14295474325)) (node (lf 16443220117) (lf 963870381587218476) (lf 16443220117) (lf 16443220117)) (node (lf 51133398212635) (lf 122605479264276) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 7969840193544191967244) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 138551552344184) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 963865985822670894) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 860290894329774122) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506491) (lf 747687703466000420) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496839159812) (lf 3449251) (lf 6936804527508742930474) (lf 1188963496839159812)) (node (lf 10847144907794593103878) (lf 981868287690637336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832722061) (lf 981897976518230094) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867109) (lf 122609640030288) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140957193) (lf 981891931620196380) (lf 972880879511273532) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 819740898383806492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 945830694914506760) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445872513900345131228) (lf 7748479262460251439112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026202252887867526) (lf 117660831105088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 119852807749676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555816989) (lf 860290893927120932) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326229) (lf 6936714443421567451156) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 783705503087034384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 8265069186607118663734) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 891810589130145842) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 7969795170742057713700) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7453313358275015016484) (lf 286725)) (node (lf 270359) (lf 116557896581136) (lf 270359) (lf 270359)) (node (lf 581699) (lf 963870383869182006) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3375485) (lf 7305757423382114566186) (lf 9731907717)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 1135020364117442638) (lf 15906611341) (lf 15906611341)) (node (lf 16443662549) (lf 122610311200848) (lf 16443662549) (lf 16443662549))) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 8117540273311982485564) (lf 720655664502898824)) (node (lf 7583834159) (lf 837755296893321244) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834406084) (lf 1004423672310235144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872510601273245884) (lf 7969876220142187741192) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31338296188949) (lf 10939662400) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 116562057609260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 891817740586237988) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3375389) (lf 6272640663966070390804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3342675) (lf 882795692287361060) (lf 1597579)) (node (lf 1826971) (lf 963849490866372624) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1135023666813173818) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1062972119954849848) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 107212047745040) (lf 8707709977384637136946) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 927825091357048856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 9298140915524447191126) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259515448) (lf 6789032397843495747592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 119859854393388) (lf 9002983993249698086980) (lf 12013723795)) (node (lf 16308953267) (lf 8265069172313467502620) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1004410478438940684) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023663) (lf 6936714439023520940044) (lf 2023663) (lf 2023663))) (node (node (lf 7969714099905612644488) (lf 117661972848726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 119854821228588) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 1098983323445657636) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 7748461254658811691028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8707809048879858073636) (lf 11074117765)) (node (lf 6509830161) (lf 116557897203728) (lf 6509830161) (lf 6509830161)) (node (lf 14564253833) (lf 981902372551442496) (lf 14564253833) (lf 14564253833)) (node (lf 7449927727) (lf 1004413780731969604) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940491) (lf 89620398571544) (lf 8117450199120411656248) (lf 9731940491)) (node (lf 33538124898317) (lf 8043744270026546003992) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 122608834625599) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846119099) (lf 7231862342004387381256) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108257235091) (lf 1008913530592428078) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013838485) (lf 95661806960684) (lf 12013838485) (lf 12013838485)) (node (lf 15101272279) (lf 1004400583371014164) (lf 15101272279) (lf 15101272279)) (node (lf 17249050849) (lf 801717704855011340) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 981880382318706734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 70925010280529) (lf 945860936248999974) (lf 70925010280529) (lf 70925010280529)) (node (lf 3326259) (lf 972858889278717972) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 8117414160427787976742) (lf 11208417415)) (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 1008922878588747854) (lf 15772377291) (lf 15772377291)) (node (lf 16846332147) (lf 122608834707526) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 89620667007004) (lf 7305793462074738245692) (lf 9731956871)) (node (lf 7449468967) (lf 85766202294300) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 860290892048072712) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067180221) (lf 7231952413996934955016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838675991) (lf 107214866481210) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476094877844) (lf 1135007169977434156) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439131) (lf 1062972117538930708) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 891789697402585100) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 684626312492679184) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 1135002771931398190) (lf 16980091067) (lf 16980091067)) (node (lf 827427) (lf 945860936517435434) (lf 827427) (lf 827427)) (node (lf 3408193) (lf 7231889378995314442276) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 8117396144929766834212) (lf 77978150488493595035746308)) (node (lf 221199) (lf 79172890624016) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 1008906379606097974) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1004410481391730744) (lf 1925227) (lf 1925227))) (node (node (lf 10268844169) (lf 3359103) (lf 8117414162626811232298) (lf 10268844169)) (node (lf 12416508041) (lf 8264925054926368129048) (lf 12416508041) (lf 12416508041)) (node (lf 129757137682572) (lf 117661972234326) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121147479) (lf 1004421478253002834) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 100066497314860) (lf 891820483728162884) (lf 87970662170760)) (node (lf 7583670289) (lf 837755300114546716) (lf 7583670289) (lf 7583670289)) (node (lf 9003002018649834291348) (lf 860268902083624972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974959) (lf 1098953083654373384) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 138549404860480) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 113257751363628) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 1004413778584485924) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 9002758786880050085908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 891802891542118436) (lf 1409359877)) (node (lf 1564815) (lf 79172890787856) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 9298167921729048674362) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 1004410481660166204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 107212047908880) (lf 8707836078174203740210) (lf 13624270987)) (node (lf 837765199679471754) (lf 1008889885857677336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 117655798153302) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615731) (lf 8117197971152999383048) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 13087146028) (lf 9002983994349209714758) (lf 14161436819)) (node (lf 102816619585683) (lf 1008922875233304604) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 945860934504169484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445859000902036996286) (lf 738667310071709708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7969822190145161560200) (lf 123159530987616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67623924949035) (lf 1135030259721961516) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 1004400584578973734) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162411) (lf 9002839851673342902292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3473761) (lf 8707854084876131860516) (lf 1105927)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 1613961) (lf 1135024762163740736) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 945863686705791044) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 89620398735384) (lf 7969885253729721565240) (lf 10537279629)) (node (lf 3020201997) (lf 9298122867041077215256) (lf 3020201997) (lf 3020201997)) (node (lf 120410819158163) (lf 1004384089891045384) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732084797) (lf 6272640657369000624136) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86321931657349) (lf 1135014320159031342) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685090965) (lf 95665028186156) (lf 12685090965) (lf 12685090965)) (node (lf 123709622493337) (lf 1004406080929234964) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 828739302619283468) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 1135002771931004974) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 990896932522786854) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522871) (lf 8117540251321749930004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3277173) (lf 7969876236634862157862) (lf 1122313)) (node (lf 1315106069256880132) (lf 783709901133545496) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 8043744299713359953998) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 8117450201319434911804) (lf 13892706443)) (node (lf 96218744414351) (lf 1008892084880769052) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 1004410478170505224) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224653533) (lf 8117396129536604045320) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282175639) (lf 102265521045562) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 1008908577555300396) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1004393987374891044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 1098955282677628940) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 684626316250775568) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 927841584031465526) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1062954526829281322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7748398213060121411620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 7305757420083579682852) (lf 1335429)) (node (lf 1319067) (lf 783705507516235792) (lf 1319067) (lf 1319067)) (node (lf 178127595151426) (lf 927843783054721082) (lf 178127595151426) (lf 178127595151426)) (node (lf 7181262891) (lf 101161445752888) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739467) (lf 3506559) (lf 990885382684540970) (lf 1006739467)) (node (lf 1351817) (lf 954863186761662488) (lf 1351817) (lf 1351817)) (node (lf 61028331806791) (lf 123159530307680) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 1062972122102333528) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 10939269164) (lf 945863679390908484) (lf 5570207763)) (node (lf 1369155863667114000) (lf 116558702051356) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 47834326425623) (lf 860278797688422412) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105591) (lf 6936642381429482881036) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210760) (lf 116562058567758) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023577) (lf 14227996716) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 945860936114782244) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 8707628896098669903892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 7969903257133114802212) (lf 2483134469)) (node (lf 2214830105) (lf 8043708236831480463376) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1008919572671742016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 1004413780195098684) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 7748479288848530505784) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 7896134288639582126104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 119854821408858) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980599027) (lf 6789068426640514777096) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496389) (lf 13087211564) (lf 9002983996548232970314) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 8265105201110486532124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 1062954524816015372) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658067553) (lf 8707601870102859120652) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 981902377450422358) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 819750793988456494) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1004406082137194534) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 846758099175309332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 7969759143044550311974) (lf 2617368583)) (node (lf 1008894837687255184) (lf 79172891181072) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 50033081278475) (lf 123152819290176) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 990899682979577924) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 963859940656201752) (lf 990893079265935416) (lf 3154255887)) (node (lf 7315234829) (lf 9298140881439586730008) (lf 7315234829) (lf 7315234829)) (node (lf 133605092909203) (lf 1004393985495842824) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329235005) (lf 6936741458422261956616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295441557) (lf 116561320263734) (lf 14295441557) (lf 14295441557)) (node (lf 16443187349) (lf 100059853537324) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 7305757406889440149516) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 1135030264486920288) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1135023666007867438) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 1099000915765919782) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359035) (lf 6272640672762163413028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 8707836071577133973542) (lf 1188959098322862084)) (node (lf 56628540137479) (lf 927825091356885016) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906463941) (lf 9298122896727891165262) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 1004421477716131914) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 927848736091652124) (lf 7969903270327254335548) (lf 1187857)) (node (lf 1071961176664260774) (lf 6862972507520915324956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237781) (lf 105012487913480) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664527037) (lf 7305757404690416893960) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159239) (lf 14228414528) (lf 12282159239) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 113254932676652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 1004400584444756004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 9003074034455920082956) (lf 3227925) (lf 3227925))) (node (node (lf 121508719730829) (lf 954848892573417488) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 1008906378532094006) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1004406082942500914) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 6789203550022498926628) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 7969840206738331500580) (lf 1335431)) (node (lf 1826977) (lf 819734305072136208) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 102262634971194) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 972882535221231672) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 13087211555) (lf 9002983978956046925866) (lf 5033287691)) (node (lf 32438747504683) (lf 819738702581776408) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 138552693194864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621122649) (lf 1099000919389798492) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10134659219) (lf 113262784528428) (lf 1098986069003206724) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 1134992876326354972) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 860288693293219852) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 8707529812508821061644) (lf 2056439) (lf 2056439))) (node (node (lf 119307280490633) (lf 1008919579315667022) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515703) (lf 117655261069356) (lf 1515703) (lf 1515703)) (node (lf 123709890928797) (lf 990896932388569124) (lf 123709890928797) (lf 123709890928797)) (node (lf 3309861) (lf 7231952420594004721684) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 990882084149657636) (lf 4630814725)) (node (lf 2214797329) (lf 963886878154211344) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 123159530176576) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 1004421476776607804) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605194) (lf 107212048302096) (lf 7305793459875714990136) (lf 9887652997286160605194)) (node (lf 7315234859) (lf 963886878691082264) (lf 7315234859) (lf 7315234859)) (node (lf 12470512453668972421186) (lf 105014501302310) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243008891726479364) (lf 107214061174830) (lf 1062970465587003472) (lf 1243008891726479364)) (node (lf 16443187379) (lf 9298167905236374257692) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248486510616) (lf 1004392886789505044) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8658034753) (lf 6789167508031340363788) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 117658683834454) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 954865387261345838) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 909832139229970470) (lf 1827031) (lf 1827031)) (node (lf 3195187) (lf 9002893894868871446548) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 7969822193439333613606) (lf 11208302727)) (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 138546787516480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 1098986074036666436) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 89620399128600) (lf 8117540271112959230008) (lf 3154239495)) (node (lf 59927477723149) (lf 83570937692184) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206032956583854226) (lf 828737102455177224) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672658288700) (lf 6789203534629336137736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295408773) (lf 107214598438966) (lf 14295408773) (lf 14295408773)) (node (lf 16443023509) (lf 981884780365135916) (lf 16443023509) (lf 16443023509)) (node (lf 67626072629275) (lf 1004418175557320724) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 8117414146134136815628) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 5756068777307456864272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 981880383795314734) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 882810541734133802) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 7969741127546529169444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9731907719) (lf 3506553) (lf 7231952432688632627242) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 1008889885857513496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906463885) (lf 1008919573745631310) (lf 15906463885) (lf 15906463885)) (node (lf 1675405039932162148) (lf 118760074313808) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 44531361882121) (lf 1008895937198424092) (lf 990895278289190972) (lf 44531361882121)) (node (lf 4362461229) (lf 954863187030097948) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206597) (lf 1004418174752014344) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345131196) (lf 7969840191345168711688) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 119857706909760) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 123151745286188) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 846766896274964516) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375385) (lf 738671708118220820) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939724) (lf 819734300642869264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 116560447275062) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 1004411580500721714) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 8707664933691781955620) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p34770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec61f983b087670fcc1d945618b6a158228cc5b70a31146e2db851a894316e4250445b8812116a22fc40908bd11662048458898b102c26245cb8b66172a2e4c5b30b9148de1249236a45f0fe491751778b7a45da8f7c5bf23dd48861329220a4130fe49045219882648628f5c61723d5475e33a91d6883f101420f42718c0209c2101c24f040546c61f991b0a35b101c8d651b78b7a46da8b6c3f922d90bde1fe82f685fb0ff417e44ad8b8212b2157c265055d0ace13282b285630994158456f8b7a15ba239c41108e5129e2e084a6894b170425244ab8b8212aa1c3c3fb070d0e2e1fd838a871b0fec1c644d9882613621e4c3f907910f0e1fc83c287830fe41e0428984c60a2215ac2650569138620984e089b7104c26d45318b7e14c2297c5bf0a5d14b62df852c870b0fec1c2438987f60e2219bc267066d0ade13282b6887f103c21f44df8826137a294c5bf0a5114ae2df852a8bb316ec2ec45778b7a15da2b9c5bd0ae515c62de85708aeb16f42ba45d78b76175a2eac5bb0ba9176e2dd85daa477103c91d52138826484a8ffc26523fd461e2df9186a3170fec8c55253822a494618f91d9027d493e0ca924d909a1e0e43e87828f231e4410a524b827e478e8f1841c905b214c41647cb90fa1f2a924c0e9248f094408752458cfe490e20e92418ff221c291fc115244948f63bd8870a47701ac21f523981e203b4015441d880a107291bc5b30e8a172a26ec41309b948d611d83cf246706cc0ef478d8fde1e32918c251034948be35e83c2a45b0aac1e145cf8b66173a915c84d10f721f443d522982221fc2913c7170e3e1bf2912c405007a04f48f1841c89bb19d426e5223882610342854b11a41a2c7458883cd15e5137609784dca443104431485faa41b48345c183cf16e50f161fc83c4a43f085c11081a4a43b087c11681a4a4374844125822103f9486609284dea42f16fc2dd8554a42b0cdc01582a9038a0f1a909c5bd0b7e136218fc25f063d484612581a4a41f0c245e6520d87a60f6460f520b8826049426e52098d7a0f12903c41309b91d964238764a40b09440d643c787f20f1a901c3f90d7a0f1a900c1bd03fd47fe31480b505690bee1fe82faa3fb0bdc8fdc64d0bf547e6289853ea3ef097404c82a6a3eb47d40c7818b1e2947d67a881891e3947ce08081031d4d47c676a8f91031642028f7c1710a591d5e20486170eae47aa20dc039083547b610b8221034d47ae12e80a3054d1fe642387f8a3d3085c11081aca3cf460c09e477b908e1dea8f2c40503aa107c8d791e38ff61df63f1877ca3c31ce420051df880a106e2ff841aa3bb02648cf51658bfa45928edc6010c2a097404c8271054a1ebc3cb51d982221dca8a0c40f0b8216fc21f512984aa46ea3dec0a30549044644187bc8217044410d810aa05b40b43028601225140b681585fd205906be0d7911d0c0645020d7c5fd0bfe447a0d5c1ab043206ba8ebc12f09c10de61fa8378a3ab00cc20d91d380ea47463af87f2a39f00cc20d51cd881e019407a843e866700ac0b683330711472e26584d518c947262df9161005606e411947b791221eda8e3c21d045e04228e2c5b30b9a07748e1c84b0f13222c3c451c182e206b28dfc53b22f146f635c86b70bf546ee074810ea37306d42b144a98b8203d425451b78d7e13342b951b58fd621464298850a36701148b8802aa3631ad40db83b0840716ec2cf85d88403080410b8202a35f045409f51ad8c1a016421a51aba2a246a603b91a78f321d7e442875ea34b03f405e51a390be1e6a8d0c6d30c6d467e01680ff017946763a687f0a3371b4c340427184b200dc13851998c2618d28cbc1cd027d465606981e703d608ca8c9c41b0c6e46463fa885f90ea217a8c7c2e32101463636a86808ea71d4c437868084e30b74138518b8d3205ec1c448099012220c3f8426d80720974161860704d9107e301803d083d462608b813ea30f1a640bd852ca30b08f410a85cb0f1e224442451838f3a1de64328778a30320244418768a2ff059c347819722fb1aac8bdc78510a621fa8bcc3f502ca1a441bd86ab0f92224443b51778d7615ca758d17705a20b3c75851779d4a0b5c76651758152034a2eec5bb0bb945ce3098636a2db1b141e14007800e00148b651718242047c119516f8f7a220c43544a98c9e12a217cc3fd05f11c1e2e0864f09591c1638287150e0d45b632e831ea2d705bc1d081a48f5b1704254475b8eb61eb2402c84710091ff644188088e9b1d343fe5169890a41023d7c8830f5d459e3a8880aa2cb1b5431b482382e208ca3ffc75310451f0e3a987c28ea31d443ff47b5901a21d441047a58f4a22143df475788ba1d5c3da480f910a1e9217ac3fd05e91d5e3ab880e8f631e9444287b08f47220c3d151638f821ece43a87b2a2c305d40bc802a82db05dc0b9802a82d705b40b5802aa2bf1f5c4488886a2bb01fc043802a9e8b0b4416782b91e89456e82582d71e65456682882d71e71455e10c822103fd455613180210511454e10d822303fd454612c826ca29f1c7438a81bd078922a64548989115e0c2449f48a99152252c18288be91530c1c18888a8a29b1c7438d914b80c6019c1194a19860e0c4450c4419880a10628a4d149229600b40188f12a297452475980371d454526017803500763a928a3c2490801) (ReplayFast.packedGroup 6 0x32325d4c1b307ae1acc9924af583ae076478e4aed95da2ea42be8af495db15ec2c08aeca2b7456c16882cf1ee94d2631886e2a68f05ec29852af84864aba9a2c57b14d947f635891fca687090c0cb53418d1e1aa299fc16502ce2d7299ec165266d4cee0dc81f8825304b40948232a673131c29453378e7a090c29d92aea66b06f41f281f8a66706f41e35331837e31ae2338574948f31ac2588a4682b716a40ad930b00553216194920894a7294c65c8a5709623212529ca53096a12cc6404a5394a612bc51d532f8c9e03d4255532d81a2056410052f982d24be2995c0a9264d4ca6048810ea64f187c15952cd87d24b32992c7d707654c8e2d68702a64306f4904529388d2072494983c6a5db06cc35a857d07664bb40f0531f8842169c35d84610ade122426686390bf50556078828705f5051e0a3815500554c7602080d2a637131c29653198b6614dc0b3805d0b9d4bf632792fca62f0bd4114838ca62b189c15a53138d621b82988c1970f0a1f32987d2ed03bd4c3624f8815902a213a985c1b9029607ea984c17b0a5d4c1e0b8852ea60b172c8f286dea6070a0c95551fd8e6e47f2980d23905f54bfe20984110ae14bf607a82faa5f706f40fe52f98d260de2234c469038e15d28edd1db035a06ac0aa816aa3b7020c044816b23b600aa97bc59b0a9a175a97ac46125e91e063c081daa5eb1c5438c92f38aea4bc611187aca5df22340f052ed8f161f72948c1b30d664a440f052eb808a45d2974c04501a54b9e0b891bea5cb088c2ba52e38aa206aa96fc28105ee0bd439392dea5c30a0417d92df84520e2a922c0f524894b7605e87710ff5016e021805b00554b6e8f285caa5b3088c087527b8d7649ea96bc43b094d4a4e15982af0c524a4a96ad1ff09114b4e41488490b9d472606591c8a56b06cc95a52d1837206ec01552b587ae4ad2967c165032d4b360de9202a5971c5c38f8702a5931a54397466f8cde1cba963c71905f54b163f592c390a2173a960c6c5078d4afe26385730e3e14b295ec74b0f2e454295dc5810e6e173295cc721078d4ade0d992b58d660eca959c61f0561208e2df8822829f21bc3f34143829e050c01552b1819e4a3a2d2c7470b494abe2e7924d032d056e068815b03f54ab63a385a124b14aae17a82fb0c9a0ad2954c607254f00fc952c41704de4a8e3d087faa54308a40d2529f82da0e2a94ec6c70aed4a6e0468251020d4a660b78388a52b1b0494a529781ce043a94ac1c1066a0f22949c1c90ae94a46370888d8f1a2232947c09102154a36075810ea13302e416e82c3091e47fc84c528b836e1ad41d952898842114a943c08f248d4a16224810ea3fb47f42e645a5849e16942ed52838b42176a940c1bf0ae949fe1118108a4fb1ac42b14447888e043a93dc4610ae949e630082dd24ef09c48d18636a4cf033c1269266a4eb11842545273819e04328eec24f23b949c6230926f83921b1c2ba526d8872129a935c43909561c9c297526987660a7417c526781d60432932c0e905f1498e8e181e0a4c346d42e6525f8366078292ed241082d496e35d8574a4b309542ed47818f121e0292bc7850fd549562c584d8a48b193c17c522d8ffe1fda90ac6b10ac147f637091e590de212a8f0c54d0bb947762d185daa3b7051c0d451d590ae212202ec7591091016e02d805d04651e4e3aa8792a39f085442d51c58c0649128dfc4390a5d214e3588852a37345d406980ed05e946be43786e2a34302e4085519b84ce48528cac04523290cce1fd8332a30b16cc8c25193880a464a8bfc3fd23f945e611e91c4a28f10148ea48998a7245fa44bc39522f122562fe919a912717f48d04891872a46fa445c3fd24591d5e05187569113098c8de488587e24782441c2dd23b521f620291ce90eb00f48f247bd8c2e1ef2434c2cb23b9214e2da91b8908f00f48d7431d84be0c72134c25904d10a8e12e82a2854f097415342a584ba0a922e6c5b30b9910be203842e886b101c21a437b87ea0dea13fc25b04fd09ee12d827a84fb096c13e427984b609e222ec40908b90df61fa837c86ef0fd41bb42ed87ee0bb2137c25904dd09ae12c826a8643097c190483d87e2451a200c3f108011fbe01e8418882f101420b44c38816130a218c407086110ce2038432886f101c21b44bf881612fa260c40b0981158e2da8562893f16e424f478f8fde1e3a3f6c7ef0fd91f7e3f787de8f9f1fbc3e7421590a608523c5c8530f15205e42988168fc7214c41e478590a61e12007c7e3001d1eee3f187ba8f431f8c3d047718fc61dc23b3c7e30ecd1f1e3f187c68eab211c3aa476f908e1dba412c8471049219e4348866902b21a440a482b90fa20aa437c88b111120e644588388fb3222c3ec48579122215a3acc8910eb120de44888369053224441448139122204a3ebc8910fad1f2644887c890cb2194437484590ca2112419c86510651f8643287e08fab21943ea484390ea210a40dc8751035203643a880c8f7321d43dc476d90ea1db2418c8851061206644288188fa722143e945ef910617ba3a5c8830e95207e441881e8e272264389488f91261c4a42dc8970e25216644a871290af223c38945ef90ae17ba3cac85b0bdd1e4e42c85ee842b1e4c10a478f8f2a08523acc78f0429003e3ac800e8eab1d54007474f8e9e003a3a5c74b001d)) (q (ReplayFast.packedGroup 6 0x373c38e821d162e2c7c27c84ef0bb2371c58c857b098949de27f8b7892f30b1c6b6897901b526460e683f903ae0fb46da49798c02374c3038db906e225e42408dce92f30b1c6b686011ba6181c6dc81d5090a345a3cac48503f51d563038db90c0212046e940df83f2120c0fe40db858e35b41b8803b22a21e7c3ca8dd524ee1dec48c82c71ada00ec12c8cbf07f20fbc1fd83fd027a04fc11b80df18322f0c5f889790366059462180db269d037e3bd82c71ada00ec48c813f027a08dc12c8cbf07f20fbc1fd83fd0d1231844c88c2117f62f3c9a781b302ca036e3e6821501be036c3aa52778f2a37541638d6d06e200ec8a8879f0ef624641fc813d027e49dc9cf93c71b6a0f5c0eb93811b9d4f1e1a883451b6236b40c686631b9613946e3539f87f20fec60c8bf107ae0c6c6da83451b594e66334868aa4ef1e546ea82c71ada0dc401d91510f3e1fe43bd8797103e044448c813d027e49dc9cc8d1703a636d41a883451b6236b40c6831f1b960e5427a8c42a7330b1c6b691510f3e1fe424193bca4ef0dc448c82c71ada00ec38e821d1b9e16042bf841d098a36e46e384ef0bb630fa3cac3ad058e35b41b8803b22a21e74432879f0ff21dec20f8db90f2a1a021d6c65d075a36b23cac37112320fec3ca842117e1246608b81151b8e191c6d647958cfe0b1c6b6803b027a1e541ca8db08f2b0b1c6b6803b0cfe04f439988970532062c66a464787f20fec1d7c12f0cea0cda1d6c3f907f6195c32d8337025e371a1b8cd41273e374c1638d6d27320d746ea8605075a0dc468b82dd24ed0eb61ae8dd507f21b2436983ed03ea373a1b8cd41273e374c9d69399068636b41ae8dd50cba0b1c6b6834f1b620f2c65f872507f21c741f783fb07fa02e40f893bf07da36ac37e82c50af22d1c48c8b6916ae2b9c1d783ad06e2078c3c38b830c0a0964350885704d6191c3ca539f858e35b49cf93b5278b0ae46d5539fa7964e641a18dad06ba375432e82c71ada18148a8879d10ca19fc9e5939906ba37541a78db10d46372c1638d6d0c0a45443cf87f9273e13ec9dec41d1b714e7e1fd8bf1072a4e7c5545399858e35b41fc83fb1b6a4edc9cc8dad067a0d2c0918db11baa0cdc3028657277a4f2c8a8879d10ca4f149e3867ea7970b1c6b68037007e345c2428db8a78f1b5c6e783f907f61a8c6e584f718322fc41eb8395162e054455453c587f20fec09183370cae0b1c6b6834b1baa181434053bda73236b41fc83fb02460cdc32b82c71ada0d2c6ea86051b6a374c36a93bd0ea61e729dec2c71ada37543028db5276e09aa93bd3ad058e49dc6b653ad8c2a4eb46d55399858e35b49cc8dd30c0236d49db826b0f2e1ebc9de93991ba636d49db82c71ada0fe41fe8d17006e4eac5a38b691b564f1c9d6830927894e669cc8db4a7930b1c1348d6ca7334edc1fc8b69276a4e629dbc2c71ada0b6c16093b6a78f0b1c6b6860104e24eb43cf879b0ede217c06183d70c6d4f161638d6d04e21e6c42f86010c694f0e62e839517f14ef61fc8b69277e4e62163c3f9058e4efc6d58297277a4f0c6a0834706b236b46da83a905762da29dec29719aa0a546d8822b045e08741fe83ff1b6a0d646a081a503124ef417f830b021e278a9e0c3f907fa4f029e1c133058e4efc6d582951b6208ac1fc821d07fa33540d2818927832a8c544829f14e94efe1fc83fd27490b1e9df82c706b2350468b82951b6208ac117821d052e335408381a5031203f44f353bfa77e345c16383591a8200d41ad8dd5068236b414a8db1276217f46e993b5057a36aa9dfc2c7277b0d646a082951b6208ac117821d052e37040878cd5034a040c0c489e0858f36d468b82c7052a36c4117821d052e335408383ff01fa280a163c2df058e4eda9ddc3fb27732e0c1c88b64a76f374c6d593b587f20ff495953b385760ea45ba53b18cba045491e831f0f8a04443bd886b027a0e5c33f523d87260e4409e923d0cfd4ebe04c80c0a75b0fe41fe860f0c260adc05a8dbea7570ea430a91f6a7531db43cd53a78ff210729d2c0a9055d4e8e02a8434a74300ec09e918304dd4e7e0cf829aa73b198c08e84c2a737374c16e8d16a7330ea46d553978cba19fa90cc66924314d6e29c935aa72b0fcc3598856a7271f243f25391807e4a8e20b92a322a14e3e132826305ed19ce26b85308cdf19cc337538d8d661b829c5c32d026219a41b35389807609a29c3c68323f54e1612981710bb21c5c297538384361eb29c0c5a9160e169c61083df16d14dfe316848ca6fb05c40d340af815e0294246530d848e036498685cea6f7033c12681fea6f300c4302937780f24dd68d3826ea6e7014c019807926e3474420c536f8d1e059c39e824322fb45f40ca536d83921b1c2b953058e6e4c129b5c0e501ce00aa941c74725054da60d986b307614d9e12785d8a6cb09542ee514d8e32453417d5363884214329b0c69302d20dea9afc3df053e4ada9aec58103c14d6e0b3868f0a311e563d08794a6b30c6433c8368a6af12bc53b529187ae4a42387c84d109e21ec43386ab0e1e19523e7c5cf269e1f3c42a5355819a4d4e0b6802b064a0e228d9c0a904ca46ca9a8c691072a1a9a931c23d036a15f493185caa5db08f4976533d872a4cf29a7c39502ca1a441bd534d85ae0b44792534b9ea60b3c80853258a72) (ReplayFast.packedGroup 6 0xa2400e804f00220a44149828d165e08ac396822f0e3a08746bc8a011b06112c0d68d9b0d4610840b084ab1b22043c8ee8a529403334430193d5083a1fec3b3807702063642282c0db05220a4c146822b043a288422581ad140233446bc8da71b36063c282835d1afa347e1ff8aa894030fec06d83fd052208ac10e829305120044510844b035a007400d8a01058e347c6f9850506ba37a40b04df3859e34e26f4c21d044a07fc2408f449a3f08bc10e8485021e034c0f882cd05a23902500c0db052208ac10e82931442112c0d6822f1402120c242810f07f60ff4144801b00220a4416380d303e21c74392870307f237a47048dd91a3e388c71286d92765280606d8293045e087408382910456288422581ad140237a4714835d1c1137a61fd8de91be60c144f0839113fd37ce1fd83fd14de0e445a14a01852608bc10e8107052208ac0d682c71402347c1ff8de994064eec53a4d1f9c520d2c6f94a0187f237a41ff8ce11a3e376407e83a9140137a6115821d035a0fe45b48a750752376466c818f1bd1288651080db05220a346c18e0d1cbe4f4c1a58df906ba38b41ff83f9058e2da41d48ddea54b040c7244a219442181c06d828d052636fe9ea92a49443036c1468da701b60a341a58d7514420d746be4a2181b60a4c1468cd1165e361c1488d7907f21cb4117821d07fe12ac6c8810f0206288451183a9092a35c46df8d8ca7ab00fc0198cd0a7a70ae41638ddea7a3045c749c3f907f6191c19b866b1d254f3e08a81171aea191c6cb53cd806610748e88076a7970ae41638dd89c2b040c70a53c78ece01e29ddc17f07f64f1c9dd93c9872a0e5c5ab53c787fa0c2c18087951799355603b807d00aa06246aa42c787f20fec1fe82c7055d4f161b58363277b0fe41fd93b782460cda9d6d17b03294e6e37a868aa587219433f51738aca136274cc05500f1375601d818926ed374e02a8dcf831201e26e5c0a9056d371e04c80bc9b831fe443e4dbf87f20ff431480b5056d36f630b845c9b7300c40178d3c8f9b4b0c3e64db58a7632826d5c7ff100535b6302826e9a83469c03c4d17a34e454266ac5b901c608524f2c9e50726279a597c3fb07fa224e035828886e33a646808d611c3e366c0c49378858f006c14440db9b6a36e41638d6d06e200dc68b84851ba618049d680db11261ff442e8b2f0c6d224e6da8db9058e35b41b880371a2e12146e993ad08f236fc0188cd50006370422e8495088636f21b8cdc11b6a36e44498dd3090a11dc68b8dbf01360dc46a0879f0ede040405e4d419a2e4f241b8c2c71ada0dc41618daa912736d46dc82c71ada224c68b84791b7e036c48c8b2f86e20b146d549198c0245448d1917281b724646e780db1a821b4c5974893a75a0b1c6b686011232373c06d8d4105ba09c43cd885f0c6e224c597c6d9165d36d616392a91ad936c63d0826e965f36d41ae8dd49233370459782c71ada24646dc848108ea120c6e98dbf1a2e18049d6803704e2026c65fc7970f3e1e6c3fe876f10be117405e84b30c69246659782c71ada1d56303939089f3063c03c43ad8146185c22f40db92320b1c6b6803b01b60fec27c8dcf27361e5c3cf879d02221dec432813f027a1d541d68dd5277a32fc6da8351278e36c41c88dad872e300265fd3bd123213e46e7939b0f2e04443ce8865058e35b401d879f0ef604fc09e8755075a37549db8dd3275a1e6c42f8b2f01b632fc1fc83ef07fa0f3c1ee86330e86372c6d8833f1b5a0c7433186610cbe05946e3837b09d61f2c5df864110b1372e48c84f91b9e4e6c3cb81110f3a21941638d6d00761e7c3bd813f027a1d541d68dd501b60fe41fd818d0722372c27a8beaa77b246427c8dcf27361e5c088879d10ca0b1c6b6803b0f3e1dec09f813d0eaa0eb46ea93b71ba64eb43cd885f165e036c9de8db507ba18da9dec0db06a20d146d88dad07220c7a1d6c0db04760eb4340867f07ba1ce41cb8db5080236c43f483390f9636b49a7831ea76f0b1c6b6803b123213e46e7939b0f3e1dec09e813f0f2e044406d83f90dea4edc6e5818d1b620d4419f8db51b5a0f3c1ee8321184e198c2758dc6a76f4edc66a8755058e35b401d84f91b9e4e6c3cf87f9089a4ef29dbc2c71ada00ec48c84f91b9e4e6c3cf877b027a04fc3cb811101b606240c58db11b960d4419f84f51b6a36b434583cf273f195c1904755858e35b427c87551b9d4e6e59782c71ada00ec3aa9150965f0b1c6b683f9276e0dc46da8dab058a0b0c6e98d170df626460fb83ec89f30b1c6b6803b09f23754302826f09f237541d682c71ada181448c803b0f3e1e743bd8865132113e648c82c71ada00ec5978cd509f21e7c3bd813f027a075c0c4939a89f30b1c6b684f927114e6e6da83511b612cbe1638d6d00762cbc6dc860727361e7c137539b858e35b4303803b274d2cbe210857902661cb4117871d043a089422684431b9617646de8dc10956171463384951b7e11e468b81fb03aa2cba4c8c13f0d021b244c85381839a1b241f6527787ae2da24bcc7cd0f0a06523cac3fb07fa2edc1ca8a8889f30b1c27c8d6c81b70b1c6b680db09f34f141b8c2c71ada4efc9da939a81b70dc448c82c71ada00ec09980db0bc6181c30286011b7237546e98979027e1dcc40f92770f2a2c5c34484f88f2b0874112879489f3))) (q (q (ReplayFast.packedGroup 6 0xfec1fe8d011ae20b8c5dc831386c20d9c34483ec830f0c7c9d387c4813f027c0c38cd91b06344c1898da706960cfc1a28d3d1af235f42b193bf1ae21ed406d83f907fa0b8c1ff8bbd17862be41eb8689179d1ed669e803d0c8f07349254313813e33646898313062f4efc6b84313813e33646c181871a260c4c9de8d3d007a0fe41fd83370226191c6cb865b1b0e19fc22f841f1b461fec6e7877d1afa04fc09e8339046e0c5c6bc43138c8e365c32d85f11aaa35c41898da310da117e243847f1b3e363405186170aae13143da845e90db17c46aa8d710c8e365c32d8005279e34f419e83431af235f420e87f710ca356433f43138be235546b886150c8e365c32d83131a7a0d0c6be86d505921a04436885f22c90c4e3238d970cb60c4c43886810d920fe436a86d31afa26446cf4d0f8626218c31b4cd999b20d1c0c3864706820cec69c8d0f1c1a352470d8db91c11343e69c834119b20d241a381870c8e343c6928e2d277e17946ef4d0f9a5e343c6a693bf0bca3512697c71d0c5a1c9437f8d2f1bb236e46914dd9a77e37646ee86d507fe0b545c24dd9822e196c01e80db07fa0afc1718dd9247a2d1a6ecc3fb07fa2d0a6dccdcf1b0f0c4c4384d2f9a5e38f49df85e51bcd34e619d8341069234e47218e29277e17946f84cd98692027c6c38db919b234dc19d8e25068239049df85e51bdd33660c38cd899cf1e8c13e4cd9a76a191c1a383410676339c6a28de71bb200f408b8de9027a062414b8cd89bd31de43fb841e99cf19e406d83f907fa339c70482bb05c62d245a38b450a1a0f441e78b530b562b82673c5e51a9a38f401e865b022e353406d822b043a0fec1fe82e3052e06946738189278248f45434db99cb64ed46ef8341067638b470685e581b60ff42f24187813e036c1fe81870c0617f46c18e5b06820cec9da8e2d1c1a17946ef4187813e0fe41fd8de90bfe361c335833706920d2c08981871a79361e06d83fd1b4e3a841a0833b276a390c7148df10bcb0aec6dc4187807a17fc2f280db04b619ac19f8345069235f46898da31af234046b881870ee611fc6c680a30e96014c02c8cd10892361a0c3c13d027e06340eb8d9b030e367a6f4cd830692397a04fc09f0c0e18143008d251cbe396c19f8345069634047068e2d1aa2377c01d856305824e243cf877b027a06340c48e5308a233b204fd2a7013d372e30a86349b7f00fc13746a1883a464431a465980a64dda2b1c11327a10c5e33c864706320fe41fd8395072e2fa45f881b30a1a15e40f087870fae0ec49b486590d010c4e3fc841e830f1bd427a868a813f36fc3238cc51a4a393c6a8803b1b960c4c0c3826f0cb6045c20580db04b60fbc3cb879f0f3a207c3bd8865098613148c4813d0cfe1a0429c868f02ce1ac42bf81b5046e1ccc355889910fe014c3f182150e96027c2b141878cb603dc01d811707f20fec13787970f3e1e743cd881f0ef621943dc84c5231204f433f86810afe061c1ca86a1072e2fa4724929105a20c5a189c0f70076036c72f833f068a3834716826f0f361ee472483ff1bd20b3472d83131a02377a6f4c2db062f194c18b407380a606240394dd58c2a18dc1eb91ea9b9f196c8c64dcb81b60ff49df8ddf05720b8c4fe8b4706222d3a6dfd3bd0be20cf41a192a71a4a38347168d551bbe0b046df431385c60ffc1894dbf9aaa377c71680db07fa36e61718db187fe2d1a6b0cdb110e5356606d83fd07fe0b8c3ca8157178535561fc83fd1b9534261718dde9a030fe41fe861f1b9533ce011833684d709ac670d1a30c69336e04d845c999b0c041858bca8ed71dac3af807699931da43fe845c965f459c22e45058ede4eba1b8c30906222a2206dc0db07f60ff4146829305220a24027850506e233446bc8d3d1b7206249e78a0180f21d8c3bc813c86e3141406d83fb07fa0a24027829105260a3459783710c0e180466482690f3e28043b28d51199a352422584f91ac1332606d82c7059e0ae49e98d1b090a37ba500c0db0a0a0fec1fe83710c0a280430086070bca0a341498b2f04b20a2400e804f0f2e1e7c6708cdb19da34243a5848508ee332404d8cf299c31d946e74a0185220a4c6708d011402469c9c44d0185224f2a1b8c0db051a0a4c2828b2f06e209ba597c03b1b7233321b8c3710a0a036c1fd83fd0512007414882930f3e1dec3fc8b2f19c2333401d841d19da336c2258d0119ef063409e4cdb822a045c7498cda965f036c282879f0eca28041fd83fd051a36e4144804f165e37546aa81031ab1288608b813c94030fec1fe828d1b720a24027829114410dc628280db051a28046dc826f0a0a28043cf87f910fa1d941fd80db07fa0a346dc8289009e0a441b88a219c2a01da1b8c3711402141406d83fb07fa0a240278dd51aa10dc6500850501b60fec1fe8289009e0a44149828d0cf2112c51083709403141406d8293199a00ec137879f0ff2107c676844b19ed141606d8293051a141450086051bd237cc6df8cec9be728040188de90a0a181406d83fb07fa0a24027826f0f3e1d943fc807710fa4a926f4c5051402181406d83fb07fa0a240278291089633dc018826f0f3e1d9403b80791c2a063c0818e7e99ef036c1498d01052233843518b2f0e5a08bc38e821d0956043c2ee8a5319ed28860c793789403141406d83fb07fa) (ReplayFast.packedGroup 6 0x211c08a86810cfe08dc0da866106420c7c2bf856107ae059441d883f0f961f7c3c7934f00ae4ada6dac5bb0b7e16f429c8db49be313dc90b4def8fe2105a31bc75d0ec21d3442f84330bbe18da3a9c7530fed37a62578c929bcf02e42454bd7988a327c1838bd69bbb17fc8c94dd98b7a17046e7c0b50c5211ca6dcc6f90b5d36b63fb84188a2f0d440d445158a2e145424e849b239d369e00d80d29b3f0374070874a9b3721ec3554add8b7e16f469b4ad787120c9c2fd4a6594ca2b74568858115ad2b762be857f15b9365e08b8d918c0648926c6c1171b0f1fbc6becae50ff535e669b850c9aeb16ec2df85c1156e2b242578aca9ae314f46acc8310fe528fe2588a3e9a2f345c03e4d5585c609f26a6c12509c135262df85bd1a79351633492129a7b049426d4d398efa04fa69bc41323ad34be1ca813c9a4734a491d8d189a37187424546e38e6e1b8a689c6c703920f1a003c60310d621c408887f9000e1072684c6130d4317fc35046618cc21acc1904d0187ce4822532ca65268a299a1d1c3a30715336608a865d027a47641904cd1842e49fa662c3a7056932fe02c827c9803026c3098cbe97db12545194beb903e1dca412c8250f892efe35d856e9773158c1904b75813602f25b6c09b0c26117257fc615059647da572c77d027926468f3827090db02cc05a83c68f731a649a347a784fa0c543dc87a68fc348b420e43ef834e0a640d443e387ae1a0204ec65f01390c6e20080a1830e1aa204ec0a1013a027c06d8df91a4a354418d836f1c1a0f8c08a83511cbe19741f743e39bf2036c6a8831b06de383401d8e2d07c609bc3008e5b1a02377c160938887c738b46fc8d51022a00ec3cf877b027e04f40eb8e5706d213d4729818b053233b218dc03b022a036c1f1827a8143028432f831b1aa11f4e302865d04de0c7c2b1c1110f2d09ee2b1879704de178c2ef831f0f4a09ea2b1c7a30222158a18dc31b01390f8e9df8d08863734943e9809f1bf2036c69283e306de383408a83f907fa2efc1a8831b07de397a3e9d3bf0f7b26446ef43ef807618141f7826e87c74efc1f18dde8cbf4aa404e46338eb21f921f7c3f90f3e1e743bd8865027e4e0434043e387f20fec1fe8beb17720a7c5ad42e9823a0ba21f0c607007e454218ec2c50ea90ba633184c4814302740508e2d1a4600fc303826f0f3e1fe417491df1c810c4e66a885a85d300fc303826f0f2e34046ee87af01b6096c15c82e30f7a11fc71a40a1813a0284692803f0c0e4a8c16082db1a364ed469b40a1813a027c95480a085474efc6ef40a19aa200ec6fc836901420ba472d860105b609bc3cb87af0546377c22f8d548547036c1d4861505c60a8a174cd011bbe0b041d4811527121e5c088939f0d1502866a880db07f2087411283fd0d92028472d8d010dea377c72b81fd0752075c57240a18076331430082db04de1e5c3ce879b0f5e04443f0885f0142377c1898d5483a3062c03c40a1822a036c1f783a90c2a0a8c153832107c20f8c18e863305d60ba4050865f0cc21d0c0e88373239d1f0600683208f67181c323c03f08390c5e30a8636830f1fb4440409d813e360c68981870c8e35d43e98d3d062e35e41ab8da70cba180c6be83a90f66001408e8d97013a0fe436b8d9f03e613b458583dd18311ece1d4865d06421f0408887b310d61a0436486d50dae368c6cf81f310da47ac23f8d8c8fa735f46ba813306d21f4c0e6803d022a04fc3b9877902221fdc9df8d7107520c8457bc5e308392b961718af693230b8c06d47d39afa0fe49df8d7107521f4c436868916160f6460c486d87f221b458983db160d21b61fc83d907be30823e9c3f916da2b945b486890f6b0f745ba4647813e360c0c38d791aea0fe41a783511a7a369c08a803d0cba191c438877b027e07343da83ec8c8f180c01e83f90d021b2432383ec8f6b369c32e8603007a1b2404ed2430d01015e12d809d00ae003a3cac111063d117e2f8868a8627183c31b41879aea036c1b78d13030e178c2ff86031b46369c6808d7106261e543da8d3d10da365c08e845e8f6b045401e813d23b20c7a3cacd011ae2036c1b783f907f605fc1cb879517d20a7c5ab43139a0235c41fc8313075235f437b83ed06ba073469e8115007a4942189c3f907f62fb20c3cd7501b60dbc1fd8313030e1ed46d68bf08f6b35d41898d3d030e036c1b787d31b4e26446cb87b51b21264632e80db06de0fec08e831f0f8a0444412886b098a1a0433f86a3072e366c0ae84f715fa15fc6cf47d381b60dbc2788d97023a2bfa0c3cd3d01b60dbc0c38005001604746cb8d9110da1ed44c88cd1083a474403c47b59b4e1c7410e83fb09da139c6cf85db1b361a8c2e28c10830f34f406d836f0fa6061c6d38aff0f69061e06d836f0cba061a3e9c0db06de0fec00093d513222bfc6d3865d000e1efc088880f0fa621ac33f86a304f20e646cd82ff033e29c257fc4f11b2e198c18f9229082d26461fd8a970f6a067c6d38d9b0d4630023dac3f907f61ed2436c3f907f613c43dacbf1152e2fac1ae81511afa0f3c57f43138626344a2f5c75b0ff50c4e6ba803d022a036c1b78313039a04fc9df87731ae21e8c08882e30ac709ec2f5831e862736446ba813301b60dbc1c783f907f6158c6d1865306262ffa2b1cd750266036c1b7838f07f2)) (q (ReplayFast.packedGroup 6 0x1942a61c12b046546be8d787e6a9832dfca5fc307169952f635a8856a9772d1c1cb8a6e886f183421b54b9832e45ec35454b782f60e2aa5ad34f16b1339e6738796a9672ddc1888a0484d7184c1354cbf8c1a32faa58c2190a5d52be10c85dca95b054497454ab863210041e583c4a9532d5c18889fe973b2e74a3554a7847652961ee8884a94720e43f354a1806e371c9d4d3a922a14bbe0da92ef26254dd6018805317734dd403b42058cba2ee20f2c3b506cd078e0f1820503c9468e2d991a326b9527e3588858a693160495d91e5269152761e292aaa39b48ec8e682f4a93732e456f8caf8a6e32baa4cc30d061e2892a4bc30d061e28baa4ac2bf1fc5285e0e0915c9423285c186830f060628429aac0c726a9524e62b947f96364e9c6294f37a8fe3cdaa48ca5706163172a47c5950df952363648680a91751e464e4793822a1e4aa44c1c90791521e8e8807ca90b412c15f8ff0a907014c9e64f379fea0af479b545381da514aa40c2bf1d8151fe16b82bf1e454e4e39f8241272551f61858c390962315aa3dc241030f10040c386aaa8f32b0c29d8c96902b0c2c62b8c3918ba091c06c84b10e7a128440a85cea8af088ca2b82f4999b315c17f8be0942f333451682ff142d51de2c784c70a0d51d629d93a6a8e714ec5d554718d2205948e7546f8e7a090c29d85ce9b4f00446d3546d94fe14d453d4b9d8a7614e45ce546b95062eb429b8ba08f631ec413e54698f5620148d6546784924b12a32c9e1061229baa31d43d011a518653a830714dd516ea2d8b82a7274d3c9c98400a8bf0e4c538545da88e0234541545b860e2d42763c02f1d8d516643b88810f921fb41bd82070801515e1dc80b1255551561dc82b4a8a702a417a5451849a0954577524fa49e173aa27ca7506222782a26ca0706222de2a25c229020d46d691b91b510794b163a292c51079512602a93cca88f2e0ca22c311141d510e35a91d4a883008c069543f8b4e1bf2a1ed43d06120c1c501543d968e0c444fe543b82f60a041c543a385020e8a6cdc6910d55030e42686911b3502fe0618003017d50e6081901aa86f467443e543589622e32433c1bd0789213e07482f48cab213c4338654a8670c145a75431a85a50be62e82ff17c950b61868303179950ae1788650a85303a4a13c24d021d5096570830715cd508e12681f8a8430444190541fa3fe1232a0ec65d022a0c82a0dc5eb08395066a0c82d505a63cdaa0ccf2705ae408aa0bc24d020d505608a93cea8271c841e183c505e202c4159426b8c0209aa4c8c03713214c661219318866717dc19954058d2a50128fec57b23f94c36258930ca6931cd49a4535d847a4d72949c6c72525236611e88d8a7af15f49eb52d38a6a4b4aa08c03b04dd503e01c841c99ab0fdc66a53ab85924eaa8a6c0f12299224639e8890a8130b2ca0453ef82ee4fba1d1c16f074519ce34a8672a70b15249c2536987ae4da2998c59726614aee11e92baa4f7165493d488b8d8a222a20dc405083520f63a2883ca43313c490c540d842e088c086540b859a0ae484554098132185415254078c061072a02c5f90bee4584015843d0a5d500e23280ef094d4c2634c9308a8031a441bc53ff8152029417c53fd890a042a9fdc1bf0ae54fe612785d6a7ef11cc24453f58c4211ca9f9c6190bf54fc60328232a7df0a141c553eda7da040c0808eaca7db3c2407e8f68a7d709340738232a7d309040ca48d98afa172a46bc8d711b217ea9e8c53527a14f9e9f3857d163612bc58a53e7986a12bc62953e58c9617ea9f1c58b08c24bd42ed8217043615d439087aca7c319ac34553df81520ad29eec7190e421bf29edc6bd06460f9c1e28221070949a60d8822324d14f5e0da93d6a7b308f40ef53d7847a07829eac30d0622282a9e9c0d91b3e1da405e4adb87260e4456d53d18e7a4d029e7c65d063d4b4e39e824325a64d6a9e5c81f09854f06289939ca77b07c497553bb822e045470153b38cd213829d7c82910ed4e9e39e9262a73f36840eb8d80a70331a464b84b114894dde000841ca68f108463341a38b7616fc0d18554a68b07e42d74dd3805e374a720c5bf0b8239022aec5bf0b8215728c1d18324fd4c960f892e8948f16ec2e08df319322b140478a4699ef045c67b4cc58222097c2f783210c1e331295bc2f905114a9e08193cca54b1d7c3ba527f807604f2928c3570a11490e2df85c11b9248ec734523d8b7e1704708923b1b65348e2df85c11a4548b605482b2a42713c46a451f78b7a17040558472a3cf08c410f810ea3b31d348d6419f833e37c28ebc2bd234f04046e34d4589d635128d1c78d0e25464e1a38e068f4f0b8c3d3518d8afa2e92750c11d06413a4e24a88469cff073472fc6c90b5d36e624a8513156d07d60fa85bb0b7a140c6dc4e5787ea1a4442b4e538c3e0ad2727c36f1b7539262768d489c87185c2f74e419ade48ec6c54e3d834237c22aecdbb247639122adc55d0ab6473a71ac5bf0b82373491d8e6a9a9b16fc2de8d4c9c53374491d8e6c9c4b0d7c6d04e238c3e18ea70dc55705d138561af8d989a73106469c87fa9c131ffc6d64df39be616ec2df8c8f0a6e32626f9c5bb0b7e2c9629d9324908f01643068432907f14ec63a483b8b7a170424a855716491986121873d0ac3172c91586aa80af19743be8603080a) (q (ReplayFast.packedGroup 6 0x513c1bb80dc87570144326864f0e4e0eac0749525088e1b3c257874f14ed1b3e02883ab0e4e1934a92844701d21d043a78a7515060924a28884d109221ec367838f072650ec53846cf87e203a4393864d2a4a111c3a78a83012216cc39087190c7a519c1e587cd14e21a4442b86a90cf21b3ca9e8a848f9b1c9c140839f296d1d3e048825123de4a6a223d5310bf605c4209840f0a610eae3268727289e03742a58377aa3e513206ed51b0622245c48d85fa8187104c207852880a3090c0bf87410c9e54dc07080c3267e2e7402884af17122ddca598b8f16b201bc0748d9b021e21fc440824d10a21e143f68ae9246e06540eb883c80a305fc0618b9d2a6e4cfc07082430e8216cc326864f0c7a5144927884d10921f2c06e8b8317422d9449983f10622519c34992f90cae014442b8115075650843ae40dd82fe030c5ce824328a2213443d95370e8203846cd82432a322d72061d5370c9a193c39380c301d2549404887cf0c9e54dc06180e901c2193439380dd095e24745c385432a5903869e493b881bb090ca28884d0f96193ca9b80c30122549407480dd0e821934390872701c22e0c49b8b651266519c0b283cb249e04cc1bb884f05361d3c139832b05520d941e291610cd2085c29884470a590dde1e5827528260ddc5b9831907a22dbc1b240e184865144426887b0f962124327953701860244a9280e90e821934a9d940512262d642fd87cd01c2213a061d44729520e5406140dd8c9e54dc1c780c32a4a03a43268727012203743e7c533298e549c2fd8211899254aa06ec64f2a6e0e3c3a0864d01ba12bc5bb8b8f16b224746cd887f10a22e1c91b85430d0e1324210951c81bb193ca9b838f04861d04a28884d10f603745c78d9b16b103763279537071e030c04887cf109e090ca28884901d203dc3a085b30c9a1c841088b83126a24c45b2893307e24b140b283cb249e4abc017874f06560f140d881bd0eb20374579474f96224f7ca0b42118c9e54dc1c780c301221f3c427824328a2213443d87cb1092549407487410c9a54e42fd953b1b36038612192c507960fc440980f70b661c8448689110422493c99b802f2a7e0cac1e281b1037a1d6457180dd81c203743a7553f96aa4f7c1e78107049a2b8a108c63d0e4e084425084272a2e2d6aa9ec6ff0e02121c085553b8e82366c5ab553984861c843938413081e009c48d89130a624aac962816504420f2ca00831907891f3e1219451109a1f2c0bf838f0e821934327827505161f3c96283cb0f9a2d94499816506ee504c927831916e604cc1e8836916df1a145da47cd84864b141e582f104ea03a40bf864d0f9a4d3ca098b5507a22d9c5b7810ea8270caca0940c384861d04a2394b3295214ec25780c328a154de1408727073e4b7c1c3826505e654d6193832323f6009c95554b584ce104c33a85fa80a32e74121933f255e493c017807700a2015402994b4aa67531c53c5531918e23242fd4933926624dc2fd491d923a247c2fd492b925224ac2fd47cdaa6247ec48787cd118d54c646487cd122554861938388a80b0e4c6cd537d8d2605a4390872710561f2ca9051ef8e5a1c9c2a591ef10464df426b80a7008a5012a97c2430a76030ca85552daa2e1324224952baa5614b2a8cd50b109a21ec29d9518aa57086408755298a9a4d92a93c413081e24ac2948537124954961328263109d2e261218741095e2e3c44c8b88aa47458429755218a324be425e83190ced547e26491eeaa3b15e4283551b914e22942fd55198d1e1aaaa8bc543099214a2a8aca0f060a2d42a89c5950ae9544605682b2a90b15dc1108530a13b4274a42488d8d6206d436f888d03bd46be39983db048246bca8747918fb21e42a87c3db072e221284ec2b905a24272a86c3dd15dd3d162a1850a9dbb0ae476e4f379e8a3cda940c9e305fe279a2ccc59925014eb69d686a8aa1714ec39e85ceaa130c8c8c552db846e1ccc2c0853b0dc74b6c371550782d21462a82d4532555540625a9500aa0750d45065501895e28128e1d1c30b953cfea808f2505723cfaa80c2cf057a3f8aa7fca1529fb0c3c1848b4c942b28541818a0aa8d351a465f54fb82ca1cec9a1878510fe366a939c24d24e553e64f6830b156153de2c585d4a9eb085c2b94c13872e0e4460954f3859a0b4c79954f197662bc4a77c58107ba46d2a76c39f06d553ae25794c984865322a74c59b0ba950f6508943ca9cf0c8c68054e584420e32a71c16528011d3e09a80770ebe1d3aa70c3192801497e11e83d324bd537e2ba856f0386481aa6eca1d06162fe2930c74524c220f2a6dcc5d1562315ca6cc73d0f99535e347851a8f9b090c3e654518e82173a3c0c2370f020652906c54f0b3a17625b7c21704a20934a288b6f175a2bcca3383cb24064832a28ca7f14b6519c1e583cf240629ca5b7c24d042e08d4a6b945116c24d3c3e487e508020f2c1e7920316dd535ea3385cf0796213490187cb269e2b8c1e78b548f9f2dfc53a824314ea2dfc5ab8b7717061d0425787ce8f9b4d3c29d87cca9ab2844a1e8a0d286750cc5c054d394ea29bc1838a80a9a35344181830d1511534655882ff1521533e8b8817ca99b03340b654cb8d220e5435554c98e8219542e754c78a762e62a5ac5cf109a21243e58813094252d45c74d178062345aa62d3090872) (ReplayFast.packedGroup 6 0x4dec0dd81b922ba3342043c91d261a065c04380e117020fc412185b3032e01445a78af116c62e5c0b2868927aa0f2c1f3883d27262dc43f282e503661d62043c19717020e5c393943f0a76065c390892f15e20e7c9f78b970d124f541e591b50af215f45d2846926a6021c066810a923b065c5d58197123a4df49868197284a504aa1fc39f2875499e1269266a84b0934496892f24cd504e29d819729e22e029bec197172d4c8ea778aeaa61707141595267819e16a4085810d281a4c2c0fd804326d548ae121950b2456499a1bbc4bd06ed4c360cb930d14194c3e9be949ea61b01440cb9432a5c71f3ca3452af86320372933c53b0e7a366a8d8c4c90a592e26a998b94832f01445c4819728c2518c8d0c3a502ae4b8a44cc229021d1e0639087192645080e210850e832f080c02888990be21944075819704aa4ca20cbc051113217c432882032982499c028945b040622642f8865101d61c9c0cb838f27920c9c1c482192651065e028942528b61e04a09819716e52d2e26684610add2266028945b23620384a0980510f02530410187192a522dca3c0c051255e0144a1f930f0a7653ec037816504062dcc34493d507960f9c98681b3113204cc8d087809133014439d8b73287e4c3c344853b0b4e10849b1850f097a150c5a5889926b550fe29d94fb00a2080c07b863d255e1abe29d82430b661a440b283f50e7616042e5884d10921e0c3e5939510ae0654a00934f0d5e04d4017832100a601dc3b287c4a8272d0c1838b56a3df186431d51b1a3de46c29dcc5a9040146c65c482030e3254a40289425046e516c39d8b890e421c6431e8727298216cc29d839f2876065c1cb8b4712360fdc8d8930f0d124f541f3930d27722d2c34794130dfa15e42c8944d0b95504e1cb891b27e54ee63908719277250fa8d8c72700a20e7ca1d85b30e761c8431e85810b9621243eb941323160e245a582210d1e17ec9ca862307924c320cbc23700a2065c987868900a20e7c29d85b30e7618f49ea83cb07ce4c341f991b116961a3ca2385790b22172c8da944d909252f45be544780a214ec1cf93d507ce4c348d88b4b0e4e50ec9f7820301224dbc0858133019a031c9b1841326a550ee1318267070d46c69ea83cb0e761c8438c918b06324ee437e85790b22172c8da91b110914ee602886192771065e028839f0a7616cc11b873b04061c8431e87270b02172c42688490f061f5ca09918b07122d2c0b18221043208a43478197272a01bc986810707925086311922ca8270c64191936926194f5639087190b4e1c029dcc54329894cde9ca86b307ae221c36f4b4b96960c1c5bd530f970a0c1c5a9530d96d20c1c5a252c5a6d20f5c0d9930ea3631f5c8d88b7ca55f50948f7d2b104052e861838ae0971301445b9cb49060e2de2588c4392a2d204e42683a390f6532a101d43d00a301441018b110e320e8ca948baa874703a44098bb10e7a1c8429d83a316c61b3c5c04813a50e2a02319c5790e010e8e496892f122647ea101c64f00a22e342dc892d125e47ec38c8727141a0364588881315020e8c5c08b6307e209145b98b9f02d22ec41c98b891756094c2a785d9241a080c2c48bb315e22e941ee8885036a18ca5c4ca0d048a540c3a283930a6a173c3e7884c96e71514a8f481390262eac5b7c7190f99204e3279503141a08fc496892f23f61c9c5d8873d0a76542c4268813173e157c5b183950f9d204e3278b8d2a06283406c863d047e2ec4a85884910261284213892d125e47ec3939516962301445cb493586560f12498caf107ba2eca48ec3971701244e393855e922313349fd484faa6a0e1a028c051109e2436048912891334ebc6cd484f80a21c64427455f873e157a427c7cd28991f3e43d937d0cf24d023e6c54d29d11e9603788988e9f12f43a786768abf0a042af40dd8e421c9c26486870ced01460288b7f27aa024407480dd248e29fa1c6c4cd0ced03760288b7f27aa03740bf8b9d175a0244074864d12561c84393810f021608641988b6101d2043c10b810b0e860e32367c09101d2043c10b810b071b031c223433185020e34427833127bd03760288bad16fe4f5404880e90e86193449587210e4e03745b0810f0216085c10c80c7088e14cc29684c91729111e3488165072e090444b940504ea21dc44092ab0f921fb4a558378875701140b043778cf219da108c7a506410376048828102f6213c1c6833127be042a028c0510422037407483ab06ee111c541945d248d111e0748535250e29ea1d5c0e90c9e12bc048924714ed0dde32680dd06ee0eac223824928a22134074874101221b3c9238a828e9f0c64195837d27be09d442746cf90f61a441c986a90cf24df49238a7a888f0eac32680dd06ee0924a28884d10f6037407487410122111c9238a70888f1c9c1d18281150629ec3478447071e157e1938386888f1c9c1d186ab15050eae06e80e9250e29d21bbc0e9250e54c206ec64d0c9e1c9ca2394b3289e03741d194a906ee14d45bd831114110dde34884af0e820ddc188824907262824a28884d10f64df433c86a886ef0fd425787410b661c8431e8a0316f6091c06c930d02d2514422a884d109220ac42b87590a3206c42af84bd0aee2df2108c0510c9a1c9c1d5837701d2549422385330e4e02443a782112a650dde299864d0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x18f44278c490f9e244c68088590d6a306a45fc051061a0ddc61f46cd80a20c3c18683770e3228ac3e6949900a10e36347816722f9037606e838d0c6709340749328871b0144186830f01ba0ddc3198a2a81bb014418683770e320374a9286cd2a52193c390872718b22c644c28c3718b61cec1ef91fb0b7218c4343855f17ee0e540b2838d0d661ac460d895f18a10e3634883f50e4218f4393885710b2221c3e586e1280215fc18c838d18a11b3606e805106ee0c344868c3e81bb47bc028830f061a0ddc32787210c7a1c9ca4b88bf28c2288c5158a3113e61cec8fd85b90c620f7ca4c86870abe286c1fa8691072a05942cd86cd07da0cac33b80dd099a289c5148539261d1b36886910b0d220fd4390863d0e4e15fc3668a2910b213343e594e10ced205616882cf1e3d1b3e2c791b68c671c648ee4447808e45d21bbc64d00a21c9c367863301d20ddc2238adf0e7a2ac40488331021e042c54f82170432093405c8393102a29a41ec9263236a2b4c2bc91b71585111e1bb863301d21b3c02887210e4e111c62e80910abe304c087810b042e093405c8b4107b220f464e87eb0f164f5c65b84cd236e11f42bb44478c6602441bb86cf0e4e157c223839518262fe2223c6330e421b3c1bb87270abe042c05c80e9021e093410c82170a761cf406380cd12262a8c580828d255634041e283cb06b6111c33b4bfb97f60b5415d908297f741f415f90bc960317e42fb829b04ea0a0c448802b271605345ff4aa381d2042c06380cd1226043c10b872115460d34145949c954703a408580c7019a244c05c810f049a085c393855f0a761cf43908aa307960d4433b829125563404223cbfb088e2c04a778c1497f72c6c62093a7099a314a551c913042e17e42fb8721078a4aac141802b154619a409283689547086410b87210e4e19dc1ab8130922717e42fb832d06564c0c015474fa69a4d2a1bbc051061a0ddc55983770e820144186863301d21b3c2fc85f70c9e30ec04884af0e9e0ec458e868502162a8c1e583e7183e06cc4898c4295471c8438c86ff090e1c02489c5a7021e042c10b80b9236e31542be926322f2062c785474f80a20c341bb863d0c66193c61d84af01221d040748c610c62509c6278b1c8a330b4415c8f9686ef1d04028830d0c6603a436785f90bee193c31e872712260ddc54a8aa70d2212bc0488bfb156a0ec452f8c31047a0fd42d9863d0b9e2134424882b0f96215c34280e90c9a1c843938aa302162aac0b4874f0a312fee8d88bfa90cf0f9443351b18c621d04627c655257530c62998535155254b45554aa3821e085c6188aad0d6a313c5514c3189a616542b94bfba84e297a357c53515310dde489874100a20c3431980e90d9e193c121853b06ee12bc5f78091072a366c087887f042e093442885cb0af24f9c8db8c3086ef244c31986cf06ee0e54028830d0bf217dc35783b115fa2fec5f84c4f865634025fdc685072a090ca85884b0f1214ec028830d0c7a4f541f38be9299218b416b93dd0af2497a357c3950a7618f45fd863129910dde3198051061a244c3a086cf0bf217dc357868507622fcc57e837707964f545f84bf38486542c426887b0a761d046cd43b187d6504a1bbc6850486542c42487d7109a21ec29d8bf127aa0f9c5f481b306ee0c641d8870b0d550dde1bb80dd17e51abe04882432a1621343a08051061a03a4326872123de1abc1e582d5059a0aec62792af049a041c062886727be4aac841828b1fe9219e1958866989f14ec1e983df18422fec19587cf2362313a357c30d01d203dc3579427255d24462c98910a55f090ca85884d10f614ec3a08d9b15f91abe121950b109a1f2c29d8741061a1abc5fd81650f9e500462783192363037462246af8486542c425886f0a761d04186863d0c624d242c091fd0cf24e348d886af29f546c6390872717e22fd45f4895f899a0cac33b43778486542c426887b0a761c8439392d306ee4d02198c0e9021e042c10c83308c6701449579491255e014431994f8902b170c299853528f246c4565463392261cf495786cf00a21c8438c82430a7653741ca881502ca28b4522868712be1fa4426950f107a48dc52c83cb0c654abe028949700a20c3c18689e712260144187830d0c9e288c50d84af24570e54915491392261b3a4afc6910f961f3c1bc92af1499205639e85c30c9e0b8431e830b048e51f455894db2a1614ec42692e31029213e2a184c90a0e142433c813326191b3e02894632a4a47ec427949f0d9e52a4186839312bd52a6468839512a51b3ea3186cf293f518ca9291fb293e0142367c84f2a4a47ec32780510e421cf4a54898912be238429d86cea9531cf4186897511a2254c257952e909f518ca9280e90e4e0a041cf884ea93f263418689d8a8c70144a3091fb117e0142a30d461117a0c2c4c35461861a0c3c45648bfa8c2262418588bea8c30c3418788aea62f09941318267262d4df6a5a853080a34df4028945d812646820d3c157034d513621f8452a88f055c1d281aaa87f05140d2543384c6098414d419796860c144ff40878be21942028c08726fa065c0288719286654a450654258b1615ca9d6cb7916920c14503530d82ca1a449d64087832e2a040cb8bb1032e021c5d5491d8b2246da043d30d123a021c1f58197125a24bca09c0cf0b5a) (ReplayFast.packedGroup 6 0x2c0e097850a94d72c0c1c88a6aa5b3049433b52d395b630425f1cbe311c54abe7a780fd1dd54aae0da9318a523016413f528182064c42938c15d2771499e2db868f239d497e2ce8700a4930cb41b4521b8a8e1752907c2490b9d470e43786da8e5b1cb401551a98a86461a62bc54b25cd2f6e1718f9094a304bc26f4a4d82a24842517d4b10bb927be3488393030d10de02c843693cb27bc4f28a1f872e0e5450d49ef945e27bc1c88a1e944f166c2864a1987ba061a509ca4d144e284a50aca19142929365268309060a312a50cd4fd143129365e2831117b5285650a8a50944f289c1838a4c9433315c1828be093c7278c50c8c5d060a2f9250cca19241d278e8d48a5686e3470c1b889e7060e278a8e1cab113da0c1454851b18b1e138428551ab8a762f228d4ca19145d2c463938b1127c93a86092850698a73c2462990d4995f19747504ca98e421c9ca4242ed81c60bb252eca5f0726297260dd4a90726232a5f1c98d07222582396c72d0e56049ca614a17838a285a5eec5f50ca12f6639f840095972c6460d83d718b52a4e0928160951f526c5478acb15b12a3e29d853919512a365468a9317b22a3c565c53515952a4e5468be3195e2a4a546cbdd17b22a3c29a8aab060e2a325ecc53b0a722f625eecbe3152614dc5ee51a181d6129a3abc3a90ead45f639e873f18ad061e39f8186a2bf039c036515da18a4384776905f227f17fca414f97806246aa54fca9f07262ac2609cc1327853c7e39f947a9dbb00c48d48268997317fca244cb7849208f41218a5e98c34fbc9a94c5383123f1a559c21928952a4e5498ade803f007c00d8011050a05b40364a9395660c1c5494a8f95b22abc1838a8e86674fbc1994c4f8186548a4acc73f08021fa443d8d9b0d561a3c4ac489984322262618caaf046e2c625f9c6011a2d2f765ee830718992f665f98bd8983f1a3c6024c158bfe4f32607c7210e4e17dc33b84d100552f8e65c8c59060e2f8a5f9cca9060e31225f3c0a7014a08ca5b7c04901a52d0676e8ecc92bf188c159494b816208ca06ec05101ba257c4a5830b061a024c8d08a4492970374028895f1296024c8d0949892970374049894a92bf0374046924912be014418682ff01ba02348d08bd292bf03744af8b4116dd2f3e0b5943f00552dbe06e808d23422f0a5a0c08d249127ce1a083c892bf0374028808d0606252e8d08c40917f0b4484841bb849605441d2921b03fa022404181b9037600ac130826706c10cc629a8169117d037602880dd06625342427c535157d1b361ef92ee8663257c366805112960bfc1988c4105fe2d02366c05112961c644af82ff0662317458d8b6f0d9a317c62b8c410d124f541f38c1d053e0f2c39085a70dfa024408580b908fe4bb46298aa30ae91b3602882ff18ae310429d873d046e0f7c2c089f30b963074426884b105621bc3668c53109e12f4263935b18952f2e1918d0104420e225b7c7192a52014417f8c40968326244c392669603008c0b04ad3a816406c15d8fec9547085c96c4a8984460f22534c53b187d28c62c7856e9297257c06e833112964ac457d494b94d20cc406e8a3117ce08dc4a5894917ca257c0288721255a169c5f08bcb0e7a14ec1cb83d9080246d43f4857d10562f7c2348a8922ee085c11181c322ba043a544c4bd098e4d6c5ed4a69866203745e94a3194620cc44af80dd0e3254a45e94a31866203745f28be1179614ec1cb94ee93e716049af89f30fba0b5c3c5925e94534a04180830b151127ce1ef935f22be4e324afc05101ba2842489c5b328862362367c1c90d9d22fe2be81b52309213e2c7936c8d9b160439e93a705ae4c4a1d8c41326da273a1bccf79057e3e0a1bbc58123864d72198c0dd287a0cc49568051061a03741818bcd287a0de41ca8377176d0de606e805106060c34198943d06f22be41868303127e24f41d8437981ba0144181830d066250f45e18379176e1a249ea83cb061a0c0c5e6873b17922f0c29d94fb00de24fc49e8bf3095e042c5e080b9263e498c5e3437980a20374a1e83778e4e0e7c9f7830d060624fc49e809106ed0cc606e8051285a014418180dd061a1c64a1e83312a522f0a198d1ef01ba50f40288303061a2f241988bce86ef4d54085433181220c0c18686310a76090c39d810b0172033c57c83df0b024e9c9488bc3178e2ef42c79271227e12bc5e040dd80a20ddc06e833115622b64185890d13d90cc606e837700a20c341878aaf121a279a06ec6cd109e4ab442786cd01ba0ddc65c8c572a4a274c8fd8c97270e4f541e5873f04820e5c20087e90f960244074864d0e4e043c198810b042e303c063869102ca4e4c1bc827506323404955484f81ba0ddc028884f0f9d216600d80f12555213e38c87cd00a231041858a448f9f315c1858a508d9b1b3448686cd01ba014438c87cf06161f3452247cf8d9a2dbc06e8c408d9b03741bb80511972274c4e88cbb18ae1ccc8fd83db07e20c2c1cb824114a210043f28c9701d2193c63f85b90e66193431e87270122043c1988217181e1a4442b86b10d9e32ca06ec0dd0d9a4ab4366952500a20c341bb898523f6316439d80dd117e169ca928985270e03a4326872701221084198810b021e2fdc06380cd046a085c3e785330a72141c2648c488f9f46dc62883950d220fd43278c370b72)) (q (ReplayFast.packedGroup 6 0x109401593e508da03bc3d65527881a16dc2d989ad1376323426784cd084a13a49f292e5095611b4a9349ad89a6131c4d68b10a8ef16dc2d98ca9268e1104294842119194d1ea3b85b90b664d1a0e1c1c30055551e23385faa8ef16cc2dc86951952319c2d985b90b6e51dc63853398b1e141a8c0c5b90b66319a651c4670b2a18e42444471898e51e499c852b0e3e08848b085fb08e215da518c46714612c469f284a508d617ea251c223094615da34acca90b7216d42db85b316221a546508c792a4214a6295852904521c9c25546958b6e16d4651869519522c4429682190bae14a42cd8439237d1a5665485b90b6a1c5c39385d50bba086c34a87ad1353166c632469599522c4438b85dd043214ac20785d50d2a166c2da91bf13525512588c5b7230216d45888ca39952322c6518c470b36175c12a8311149546066548b110b7216d48c084392a8e3192aa4c7470b421752aa3c5b919522c448c084390b6a4bdc12a8a37186a31ee1888c7aa303460497b82190a5e1c5c3e651818b7216d48c08219043614bc39384ab18c946062ee87170e3214bc8c091bf8b7216d46324b118b6616d44e385b918f216dc6508413195254846488b11095608a48df87270d2a1294aa2c4630bf5550e25284a70e4e55061148530a5cb1294253872125c930066008270a53b072494e55358b2a15ba654d5412a6a32a4aa1553f8b1e26b2654c5b90b6a16cc2a18c67135a32444d784392a7e32a426993e4aa875504a9a85b90b6a16dc2d989bd194231c44dd8c8d2a861c849f284cd088a15dc11184a6aa8716dc2d995410b7231c4a9a8445094955062a395190a9a151c9f185b90b6e318aa9fc4a50f5a147411186bf0aed54f665484a48d7f1afc36185fa94330e5c50c5535aa6a11842db953d0b7216cc638854d18c554f6a9a84610b7216cc2a3953b8a86319aa9ad5352a3154e607584aaaa6f36ac2184c09872a462c60455358b6a16cc2a185471921058600b802902c12c060098b00aa671a542fd55198b6a16dc2d99519191554b602380d2800716e42da8002aa5721142c1552781e600aaa91c61d0bf5202601c94fd10121072a90c5b90b6a16dc2d98ca1087231e2a8fc74726c9547600e8160aa370b6c8b255198a9a3282001c8010e9a20343f8845b00061072a7ec5b90b6a53f2a8bc1f325d1542e05280ab0f59540e2dc85b50c26116240ec0770ece2072a7ec09b08b553ee0ea8582a9e316d42db81170981210622d87fd10814c1e092802a90370154218456790361e6a18fc663063d136e2b384df09b61a5498354e9805a01daa71c295035549861249260a7074e0c2eb54e184a6175aa6ec3eb0e09452e8a58288a9b7104c2659238a62b0eec98a46718ce219b439754d790361fd2a66c6670cca1cbaa64c23907be02ec0f04b4b8d7e2d2a412c65d023a4f3c41284c2a98f05240ac9238a6170f1409886c70d821362710c3dd2615387e7108e1f0465531634785390d55530e21c91bf230308a42554b6d96ea46045b654c182ce14e4a6b407d8e8201f2a1fc439265d173e05c81f880fb091c25a85ce80f701f4000807a8b0f50fc2c354bd87ca4ccaa5bc61d08e552ce9c7802b2472017c17d42fd84c60bf29d9c50f27661422a58c16f034952ae22f863aa943104420685f30c761222a4cc66909b12896512949906220c2c5cb4a25a9422892a54ca5706162ec2a50ca45061a281aa4ccb7929323102a4fc5a327f152765c1949718b9526e2d1824f2923154c2eb548784720f7c05d92eea90b186c31d52358b4e1c12586c133246905063038117274104ee0a0800502752b2e5868aca80e700bc039542b8c4650aa9dcc1f3277141c6316907094d71af4535517d8e7645f2a3ec6972a41157e34b855ea8f70e54a7154798d2a545a906c253241951b6019940692231afc48848678d82219a2ccc6bb0b3151ae34c94b68ce705d433953318d864cc2990c3e92641156e2da855a8a2b16e428a53d3812e4f4a6eac2c91ba94dbe29a936ea6234c442444b9da8d62e74a3654638e7a172a64cd191082d2b165628c98972329e45ca853717210ef605883bd0256072aa2fcc3f162e15f461e544ba3fe122aa21c2210ae550fe42187f4a3b347643f8542d807a00fc7bf541381d2041aa05c323245d19563a086550b9936f60518dbca8032b045c04b87972e2e542578b86a46305ac91853e7822e48929ebc36b191e0d8a9eac03323894f0e2738a92a77301142768a92a71721949c3c65b0d014d56029860117714d4e7c0818920192ee60188bb8a69b05ac0d6534b90fa00cca43472d84ce1cb29a4c03d23894d060c494d0a6530cfc37f531f8c0e5122528c67514a14c66300826ea6230d8437c8366923300ec48c50718bfe40b2617c05500a641c2587cc2f161d4c3e0708a74a61b0984139802a98630384a2f8a8294d70f9c1e34a5d94ba29aa534cc4314d22aa2587ccb718612b065608af1079a2c3a969c68f16b929761cb8a5c98372b6c969839715392f8e60d8be2a61706d42be93d8a6071a242834c1b98360e5ca544c8f82460582592c18b1f392b16647853715892b061ec83cf16e1213e592884f15814bb606394cc95af0e7ca1d8ad685870b0ca5052e7a45e4c2c90452e3881e10342294c2f996e090411d8a66961b30bc1e883dd161930be61783cf167d) (q (ReplayFast.packedGroup 6 0x2f669a8037084a3a1c1618e590c0e10743fd8771020202f46e3809b1bda376473c42c38586113c68346e3a5ba21f22c6c42114650b0e69a8037084a03f41618e79013602f4294876a858737646f682c30c0e180472c84771d3914a62df85c100a601547144517892a2812212c517084a14a43718d070b1a3964303872b046216fc2e0932b05f648ec73680550e134f340818e868dc71b8c2248e6c8dc7163472c82cf1a6a3a1c1688e9d08fe39e424a87b30fe21d3442382931ba1163621284850a2d14a615c8dec8a2f0b3c69a4471a4824e1a235c6051ac24e1a212c2d11d390c6e39b86e2854b026418d85e10bbe1ec4152431ba2a2084c3cb85e90f5e0a92109cce722a1082e2c0823d260906461ae8516828f06440a3831b0b7216dc105854718c5082e0c8854d028d071e33484ef0d1506460a3831b0b7216d40c889a90b720c6c2da8147186a175c12a8c7b146d06460a3831b08da16e42db81910cce19a40e38c630b1253d42eb41c788da19943348667028e14b411094248323051c18d846d0b7216dc0c881c71332131c4ca41c788da051c0c88413038e085c10586bf0bf626dc2c48c6a84171d1c2c685d48323071c10b820b032215cc38a85d4841716348bb41c78bba175c37681918b121a2a0a3c5b70b6616e418d8c7108da11ac0c8844508822c9c21e8449230216e42da85b318f2267c4ce86bf0b6e31c4386820b0e12051c55c86870425051e263899f133a19e464081470ae615e428185910356320c1c78529186d051e0e3814723d9084e2d985b9133a267c2db8c710b6a31e426391a917fa19e4386870919024d4443b88790f9221bca3d8319042607240e18c230d12057c641850907ae15e436f4213933e267435f85770ae648842bc85910792320c61183d70dbd070e0e381c283230c6c0c882130b7216cc2da8c790b6e31c44ce899f18ce109423842138b6e16cc2dc953b18e106462d9831b0b7216dc638953b08a6024c18d85b90b6a16cc63c845300de16dc638930917fa11b433c820b04261c2455c871119024d4443f878518ce064426381330b1e1422388c395190111ae18d85b90b6a16cc63c859708d5128e1ad8349078911ae2d985b90636267423685b518f231cc4cf93310bf50c6e251846b26721c4418d846b0b6e16cc97a858f1919128e388831b08d61c6438a846d0b6e16cc97a846109ea1294251851d19191c469f1831a8a530f740a7431b88d62a6c3888529063626ec99c89bb268e166ca7049bb8a82153c9a3431b88d614a43a3831b136f1a2c236452988d62a6c38885b50b6616dc650838f0e321c5c21c93390a86315c2948ad114a23022388ca9b08d61c6438b846d0cf21c442da820b04261c242db85b3136e328421c933918ae12ac2998ad101d652e40818a4e936f11ac3a3831b08da26dc2a6868a936f26ec2db85b5136e26e4235874706361c64236868b0b3655149c14a9b953616d42db8ca4953726ec2da85b3196926ee235854726711a9e2cd869584aa175a18dc46b0e321c5c23686790cd619a434a8b110e8e1a9c29989bb06352216442839707262a6a442caad072a2fd218dc7170e2216d410587090b6e329c6238ca5110a0c6c2db85b5188e0e3c59a93468d4f11ac58887470d2a11b433587170cf21c342da820b0e1216dc90d8ca7188e329435394e10af222140a7838f166b0e4c94c8c02910b16d42db83cb07ba0f4459a914f1851053e36f814f17b11a9e2db85b5194a311c653846d0cf21c441058709268e1a9c44087ed110a0f741e88b3510ce30a290dc46b08da19a438c871713752c4634a846d0cd211ac38c87170b6a16dc2d98ca1137710e4294469588da19a423587190e2a1184251c4a509461eb2294d541095511ae23689bb08d619a429484392a8514a6236846b243616d42d984610d0e3242235c9bb0a521a54978921b0b6216cca9f846a8d2b104c208840f2a7911ae9f28b110d7e17ec23587ad045e1a543974529a5e226ec90d846d0b6a16cc2948c90a5e326ec21c85b50b66486c9788c91137651e490d92f10b6a16cc97989c713925512979d21b0b6616d497889c7139226ec23692f32a86129433493e4a5e710e44dd52f19376118421c92e4a4d7118497949bba4d6486c2d985b7191a26ec4de85b519422d2c23093e525e21afc2fd846b0ae949ae90d85b70b6632342da858f1941486e90d859b24d616d42db93e3191549ae2a385dd0432086c935452989d613d4294521ba43617549f19518a68f16d42db8c47072e2b1a639c6670cd24fea4d6c1c90d8e0f1234ac71f0a46128a294c4390a51134e208952288db32a434a846d29ee31cc2368695195216e438b8715018626b49a394770bae085c2ba857309a62654aa354778d2a162c23653478b124c6c10c85d6a6731c6438b94c298e732a423686950b7216dc4d68c63186616242eb825518e60c4451a49ad88da4f8c34a446da8ee4d1c34a8ca90b6e16cc23689ad08724ce464649ad88da4d1c65485b70b6614a4646869528ee32a499c446da8ee4d1c34a8ca90b6216dc2d984132a4e114c4d689bb191a133c26693e5094a12ac236856d0aca086c117805b0a1d549e20993470d2a16dc2d984391376323435f84cd27ca17ec23587ad0446163c2ba5477a68e1a542db85b3081a51dca938439087626ec64684cf099a) (ReplayFast.packedGroup 6 0x1ccc8a788af130a08d4443888f0fb24d7c48d48878b6a16e44c093e312e908d64438235115e261497b897a910f3a74209841112ce4a744c081b5131a1ccc8f18209127e0fdc8a785b50e2622bc4c288870f1e254c4be816711a225ec2cd8b1092a7058c20784130f724c3c4a9816511a13a7620884130d663a72457d14f131a1ccc8f18209127e0fdc20884130b6608f42c088af0b962124428885b272a3a728a7c209127e103c208863d0c9212944ba48af8a6a14ec4be918111a1221e104893f081e104406b80e3115e46844ba4209a29e4d0c4c9820926a2262474a89750be6103c208891b07da18ec31890f521f612548804209a6a2453c9a1899313121cd474a89750c7e16e447a85f3081a1044209929d13021ac42bf891b0c7618c49898887091a02e4977820910ae478c4c65351a686453c4c988f507be246a8d8c62d23614a6647e9299120d453e8a7934311ea4dc44c2857d047a4d4474a8975270718b44c486558c7e12bc32a5371a55a469a9a8c40d08224d1e4bd85a709114d0e31991a6a653103c20985b30b6e16e44cf88d3133615248f6530f881e104c2a4852aa60f18ec24652f5881e104c0b2816725e7256c978c7b913794b7696e89d50e82276296ec73b0e7a274a967c40d08264b260ae8508a5334a644eb47058d121c1294dc8ed0f7223ea94cc57d139d49a629b88c4977f10442098bbe911b27244b683d7111923f647e857f0b02272247ec9010af623f290dc8f90b0226ba8f6c1710a55478e20784130d221a3c4a987b912f9474e0ae850ca36302e424651a79312463e457830f12354606207841302e2152c295517787ae4e328a7c9811d3f104420986bb2a693a563278e949d3b259c358929d13013a56207841101ea12b2743c221043207f273cc1bf25fd39b671488f89c5b103c208863d0c7e12b44cb4e299c4a25ec7148e2c8e0f103c20880d701b21c1a72dc53b13653966207841302ca059c7064e2d819e22d2714c30b124538962068411091538364ab87b9134d1c1e4cb8707128537e60dc814903f937b6a79901e9bbf0f44359926883cb07941b543bb8b4e143215bc62707760ada2b5c56b0a19374619b83609b8f186430d872e9b4314ec0b283952685360e8fd85fb0c3e0be26b2c32307d9358630c861f24c9354680f82cf1eb934d650694351755349609791869a0f175c2ea821b0e320be2679c59522ed137e33484de88df03bc2374ceda7fe4c72673d473150132d6a4e94a9292e5112653c4cb0a1531ee31383c498e718a42444c6b883600e496e4c578b4e143a623c2bd0072469a158c61f056130d6301923e98634f841b04c29a31e417a604c40f02ea3022611c65d0641302629684d70bf5300e8d8850e8f8300f408a818d1b0d0a9e1d487c1054d0ac672982b1015a0bea237c46f0f5930063fd87ee957712c455d4bfd81d20bea5fac23d0afa17325a9c25525ed2cd630f93de9623153ca704adfa3c604ea568c3cb059a5062556c6c507912a6e0c78e9889f3014c27c456589d61592260c0550a2654dc26045658cd2159426f4a3785020bea4ddc57f25dd26de1c892ce93530ea41718b4493330b643aa4995a7561ebc3cb827084ef044412d865d022a17bc3a58277279d252e2df92c8926b19bc19b488398262b7a43cc043260d1f4e1fa81650f1d1ef611083c486631cf419847b18d8224d23b5c2af015a252a17ec60105f91c9652887b8863f047418f4711823a1f4a2f2d4cf0465173e24594b7092114a6618930e85fb00dc16e8c00854b099417e42a3864a0e12115c721078908962a98197812606aa04ec2251cb6027416b82bf0546349204ec2a5013a3834115819701b608bc1fd83fd16860dbc1c88df914de027c05c929a854b0274706822b032e08bc1fd87bd060e4efc5b1929b07222a02115c0db07f20fec1fe8b4716ae1ef41b782b1055e37e42f88cf2832f0fec1fe95150726065a04ec225013a4efc1fc941e813b089472d8ddf0f7a0afc1158e2d069e08ac7168e5b069a360c441809c84570ff41fc8b45168e1c9438e83cb07a20ea45a993291bf108961fc821d044a0ff411583cb276a377c3de82bb0bca2d1c5a28e0d07520f3c6fc8ae1067a173c04f427b84f61e5c00587a304f108ae2948ced1c5a4ed43de8ddf01b608ac10e83fb07fa0a9415e82b9013e360c6fc8359069a35440d28e0d03120dbc54342a581b614a467680531c5a4ed43de8ddf0e220d346c18031069e0a9404e471187f60ff471693b50f7a2d0c5a380db0a5209d4115821d1c1a0a6c1c88359034a29ba294d3b50f7a377c1fd83fd052e360c15c8b4716860a64706839316a10916120824513d5109601c8418817b109472c80bd1d2a3a1c2288d070a5200cc386c1030e134dc403b40bd817a368438482971a0d1c262128e591d0e14a43848d6502061c32384c4251cb21c243018e9f017a3892386c0330fde062c8e947098a5210943848e58884b3a1c118821f084a11e423b8d351d3a043408086530b1b108452244259cf2109474e84411cda3a1c24a85c10ca61c32212c485088239b474384950462087c2e08d35021a113c68380ff0b190b0e12e80990e9502f61618e59088239b405e82c31cb211e473c8e87092a1704212870d884231a2212ce87084a194c74e44258586396424280bc8587181c01f84252545)))) (q (q (ReplayFast.packedGroup 6 0x1c9c20884130a5608a425682210e3e15dc46583f50d1a09ec2bc9057123e41d496e890b13aa27344d189dd13b225f42d986b1095e216c4288bf4921708dc2078411095a0fd429d83951392267c4e989d70b6a06d431f86b128e2215c07187e51216251a83ac40d08222374469823d091a18b432a88e0a0af1684299827b20ae169c46a50578b4e411672d89ae9f1b10342078f8ca06f0c441848f4299c310342078ce09ecb269c4e185a911f615e429985f70be6169c3e888d70b36163c7b289bca06316a42d389069f9b16a493489009f8726bc29b88d49f1b024c2294f71881a103c46a8ce111693d964dc873d138a1034207841108a61234047862d116e521c4924f438412251278ec3dd0469390e74a89429bdb166c4d94dbf87b2248a697c251011e504a670c08f08a533162d48e5a97b314cc06187170b36477447c491f8a66030c38b840f082652bc295490b8412529c5ec83d91271232e299840f082609ec3dc88cb12c214ec4ab859b12b521ce35887390dbd1f8646d853713911f4629d859b13790eb6167875484f7103c20991ec828346044d34021831a4892007c0210bee0504007868b0df237b2007c40d1312050481483ad209617fc2099045023a09ec8068021001e140c7c08fcd083a1fc43fd81110efa34bc18f43ad804217cc37a863a8283003c010827b114e17dc01385f3081a104c1d6868b0a061f4424387e1056608241678f511eca3c747b8839702811f8615c82cf1e851f4645382d1081a1f1e9549124875b008445386f91f190a3e16e901e84f73f0c010c989081a1044209802104f60a3c81b90452092155c928890a851f00841ab8021081a104c28487e111f20d4414781d70fa243b2147c8a7059a441a13dc40d082607341ab85091cd9008613d828f081a104488a9123082644842ab840f2222003c0108e1b1216209c284875b0f8e247c18f906f06da0e4c1048288851f262401385f30822104c1479037208a412408e86630aae131441388210f8e203419083ad074e0ad47f8428f86322624453828f06ba0b343e84563807e181c2b147d1807e181c208841322061f4487b428f8bee103420884130a120d8434586f7091109ee4c4840d1989003e4c4840d04f6003c1478873198b40348628607007e3382439c40d08260d5c28489b2851f003c20684130a0e26ca007c25f13124b8c0138403081a103c20884131b7e415c83c800f205240dc8229031209a0474301867f10d60a3c7ef860d0bde331430b8ff0801f104c6df907920ae097c97180270be6100c206840f0822003c88891152242449c08e86050cfe21ac0888321074e0a3c15a906f212a1834721400f8c0e00fc209907920ae097c97180270be6100c206840f082241d488891152242449c08e867f10d621cc0888321074e0a3c15a906f001e425283ac41320f210743f887fb022241d283cc6630cba450a83ad05704be4b8c01385f30806103c2088413238a44dc8a1912f023a0c841d3828f056a41e484f800f80b2028c007505784f626242068413201a431486e90e3007e198c8e24dbf9f8609ec20990dd0cc604744c4900d081a4314303840f219e229c971802708060a4c6df905f0f2e183415c8cc521013f364c4840d007a00ec8144fc386a23f0c6f6c989203e229c6f682d5090e412a7e1c8a71f1b0b3445382d1059e44242438f5c99c310342088413218a4374869856321bd1f862068411082614247e18fcd1f9e155c48547d1a20e158e3f08e1a8737181c6df427b9312229c01385f308263e3413d820907360acc3e88111063e411415c909a84f73e348a788a725c60bfc13d82930ac509ee4c4840f082609ec8228ce1206109ee303803f04f636fa2b1c98908263f7c83a8607063e158c6df4f8d86da0dbc82b8f8d0411415e4c488a7004e17cc8aa82b31fbe0ae482b4f8d86de453c896898925c6104c1c883ff052641e47ef907520ca05041ae8f8ca29f4b8c206916306de453a8b1c40d08264484207911125c60c7c3df880f12a6453e149906ea25b4b8c206840f082644b48889121052641bc1b78ce199c20c7a896c65d13124b8c301912d0cfe21ac43981110f420c7c1b78dbf05263f7a896c98925c6103c209912d208a00fc149826f20ea1e5c1b790ab8f46254a74ec209128533863df880f12a52c4601a93b0875304741d4832122c647aa4c9c1bd0781263692e867e914f229c4c4c29725c524be12c803701364af248fc0590c1a09fc1b7834b2155242e208841313562efc97f8e790ade26d410b87150bb2486a453c989081e10443aa9037206240f424a891f1d2a24fc48588a7061224ba4c4c051081a104488a840f222244642528495123d2616018860119c245423dec0dd24c909ae168826a870f0c8c1c383850e3e1ef24c0c603279925f6320863f134625ee74a894c92eb155c1d649538c1a4a422f5ccbf0bd61eca48dc71f0dfd23d63dc89c291a3258c3dc89c4846b246c4c291a7046a264c2068411127e25d4468896711ea08f44a949679d3e009c20685ad019e173a468c2351326009c8d3893f1d3e260448d8985081a15e42be88d10b9d254e9c19346927f103c20891a09237469c11a92ad1325234606788f4846b26242f986c9081a104411a88f5231e033c98348af8b465282443c40d0822122211ace9d041224fc1fb898d23c6) (ReplayFast.packedGroup 6 0x6cc09981de83b702e406185810e6e08f42e5884b10de103420881d326fe1b820c9c00f081a104c0ed81931189076e007840d0826076c0c9890483b7090c0508737001e170c2d980c3081a103c208841303b61dfc3c18829109a51bc2e585790a1a057436d88fd253a4bfc2b792e511e2088438f88f7272a14c424b94c111f5076e050800f081a103c20981db0f721b340c982430e6e030c20684130db623ec0b38195026614342bc856083b72f8c121873701861034209820b0a1a15e42e5884d10f6076a105c0c3026605740ca816511d9076e39b80c32996103420988ed032705742d4850c8143028481884110826064c0da81b3139e4a744b941938186239412189dd0e7a02842bc85cb109a21ec424800f032604cc911854311ca082c4ee873d048616cc4e281db129e08241cb94c483b70fdc3ac80d701c61f820c9c0c304861cf42bc85cb10961e244268783041606540c993d9071e0e5403783cb12c64b8c27b8365064624e41e98972814323944ee800f081a104c286813302ba241c050884b0f12076c712420b881e104c0b3816511a1076e483820b048602e40ed81dc841706c40da92ff139d076e05c89070b8615f494c83b125fe25cc0d8893907a6076a050c73d0186103c20888d928de273c97289a5095e276a007c00f0b525282007c00f13ba1cf447282430cf2030c48380a10af2172c426887b0d9a082a050c0a10469082e39e80c3081e104c10540a18e7a090c061840f08260e5c050820b8d524f4434888d08143030c43f888110a21fb446c840107620f3c4b9400f8cf209ec00780a10636082436e88e90186104420983dd29de160410583970d5a1ac42b788da8dbb1044209890507ba160410586ad0d6215bc4e6431b84f6003c05087370cf2170c061841108260c6c2b79299046a32dc91b884d1096215443d886f0fda1b7448289cd07ba21ca36ec0c30dba231436d83970d511b761ee94a510e60e5c46d46a5881e104c49d87b912890c6e2e1831b25fe4a6446486790d5a082c39b80c30486172c426887b1e3a030c48286a50db7103c209868f0d224a6a18dc7210d5a1c7c39b85b3081e104420981b10442088c29884ad06361604462890511d623ec47b824307ee059c34783128637103c38f8413044214c435686790186082c11a923707ba2134462890511f621ec1cb93d0814319e418d87370b8616cc061840f0822104c2c088fd118a241494e92ff0ade090c47881b10442088c38f86ad0e420fcc256853111ee23ec0b3868f062623ac104950f072e0282189c64906250c6e11a80c30822104c12483db246e4c1442588550d5a1ac443787ed0ade1b7c46d400f8cf2030c2bc84f5114e2624007823504920f6c36d831b068a0b447fe427b8cf216a413d46db84920f6c80f82d1063509ee39b80c3081a104473c827b0af61f444e688db048608d41ed950f072e1fa43f3887b10de1224354862d0e161b7213dc0c30db609ec91b823484f739e439b884b10aa21bc3f6827b048608d436fc3db2a1e21cc4e6427b9cf2236c358827b0dbd1b6e73c8737018617dc2f99531124e090c35885cb109621bc36d862d110d1f4673c857b124d1b361cb82348cab470c425427b87b608d2105c0c304164c1412188c4818710342078411082614cc32a86cd0f72030c295827b0e2e1c7c10c85d90ade1f445ec85070a122234344835d06be0d5c94c88a917c642ec863900f0c0e08d41ed939091531f4429986cd04f6239429d89dc911b104c2998655081a1f44366827b25922f623e8c533081e104c366852b0432195406187170bb209ec20688dd208a141c3e8868913ad1f4632a8413081a14cc366827b081e14ac10c80c30e2e176446e89d5208a141c284834b026619e4208871f0ade08843648733259e4a64480835d046e0f1444646cd8d9a195429994e10d9a22a43e889ae91531954299840d08261cd23e8c7d10d9a1954299840d082614d439a89b28fc3230c49f89a48fa322dc366473582ae1422366c6550a661b3439a92cf134d1cd632a85330d9a08d42f985f711ae1034208841311f61cd4283850913861a241af835706ba0d2c1cb89c507ba42c485990a1217640042b190b68e6b269c366c533046a1b3429c8cc513b20c4446046cd8a6608d466288e10622228232ac6550a663e3232ac655046a22a43e8853711c217dc2f9830d2a6119565fa89d317ea237445487d11f86195405c85790bee17cc7e682370b4e163c4eb87e112561cd431886cc998b1034207809108a52fd66f688a90fa214cc29c859b046a26c41888f70915314cc20784130a5608a40618727081a114c149809105f622a23e8cbf50fa2269a45bc53319c2270481b88b697eb51744d343a98cc60ea25ecce5b11a9232e6ac84188fa317dc2f988d70fa2270a32ac6551195242e1f883f70412251a465c90b1196274c29a89d88cab242c32a8bd9128e4a3c18488ba97b3242c32a88cb04122f64697831111752f6646e853913a925f631f8641123f267c74a89468cab232c32a891f062208d248fc535118119564658537121615e4299840d081e104449f8453091a023c3168fc311a63f3411e86549217232c2998f8d1bda14e42cd88d4919714cc7b2827b11962f64485891f118a16a446a491f8a7641142d48900921727544718cc51209232e20785330186)) (q (ReplayFast.packedGroup 6 0x35c4b5929d135606d42bf86b101761ccc0c980c30766235472c82370762265c189894314320822189c3f706250ec611b8e59081e104474a84a7128603541fb83b08767154c7c6420b8e7a1722103c69107261aa209ac71f0e01035e06b8135115e081a09ac135040f082c00788f8826b04d410581b7801e39b209ac5790176125c00780c30b2e04d44d78957046a0f441c991b4826b02ec24b87330d660fcc00780c3081e104c3dc8135032626bc4d589a7036e15844cb82070fba1fac42d8649128608241e8883d07660e3c14e92de840f214441687e30b96172493e8207092a146a2b0c0c31d2a24fc4a188b5136201f432091d4892f035c24b420b81ae082c24bc00f1369082e0e6800f0822104c1058579243615fc4d592ff0ade085c13dc7150bb5082e105823b0469082e13d84972652003c4cb819301761ccc2b089430412082c31f800f1361082e1eb87330d6606cc1f98713266e1e343f687df0cfa078410594a716224da22b0c3d70d6606cc1f9840d08221924389888f0f1a21bc0f091b122ed125e0078e95127e250c45a830913610ec6061840f0822104c8c289af27c6550c25281350c7a473a18dc5b9062509ee0c980bb0e661acc1f9800f124609ec4a18e950412265c0ed830b0b721f9445a885701d238b44d8427b9cb208dc0d9935f0fba1e2c66a94c9132e24fc45a41dd874e0fb206bce9f01ad064e05d800f081e104c13d40d781ae006620684110b42006424540d7801e26c406b8235061a249a06bc00f135e4b7400780d7032624fc0ee863f132d077696e80bb001e103c20981dd04f71a3c3488e0c83bb0fcc061891311f216b47144193801e22d206bc1b70d6a16d41f980bb001e030c03e884901ae1a3c0c940d781ae02ea0c9c8570c7e1904721899681af16d481b80c300fa21544248247081e104c0c9827b10ae1a3429881630f1e035c06c81dc84f718fc32081dd84f63a543524193818601f4424869110ae18fc3208193062208220c9c40f0822104caa1894081f308d439b83db246e479498940bb801e26ca00cc0270032169495680d2801f02ec0078209129a164c4608301126d003e05d85f70be60ec405d800f01f2125c4ea40f98b2602ec0ee8193118203e425a89d883bb02ec2c988c101b215844ea84b101f30fc405d81dd11c6003c18d89cd0186103c209874528ce2f8c3dc80f913864aac48245938176030c2d589d50b2616744a682090db61b34a3346db817616744a682090bee17cc1d8c3b112651b3605d859d129a07745f182810c6303745fe45aba55a003a2cec0bb0bee17cc49982ff0469164e05d840f082246844d184af13b10ec605d800f07b203e4482420f8486493a05dc0bb001e150c2d38413001e103498140bb81762704492830d06063d0a05dc0bb03bb1544007840d0826169c39a41678e8e483205dc00f0636083c0b388db118a1a240da856111ba1cf42be80bb03ba003c20684110826169c28681331bce45e20eec40f0822468446984af11c102ee061831b11b623142ac884b0f1208f42be81b50d12103420988a101760ec40ee40bb8bee17cc05d95308ac3125c00745598e7a236224bc689081a104c2ce854d0a0d059e0b3878510fe030c34782350e7e0e5c35541678186003c3448167081a104c366823527d20ec609983ba86ef4934a31431b8b222efa107c00f01f316ac20684130d12474a071c16727d102860748a36801f517400780a101c6240407c89c90b2639e207cc00f01c623744ea80a112021b342da820f02ba275c39992f51216030c2068411082616a4967850d0cf2122c18d80cf117603e411f8543137a1aa443f882d042a15649ad431b8bee17cc2068411091218b449591af0469083e20784130d1e1a4497940e38142038c06185f30a9a229c31d820f0c62240c2cf92ce841f030c4c4840d0f8e412a0c9c8c11346035c4bd413787ca4bea09ac5b70b6a26e2071c0a1120e167c2a692ce8143003c05089d70b365282050c00f014223744ea831b117604d44a3893f133e038c3248192826b0c6c399823725ea22740618403081e10442098e950412267c1ee839703b616e43f487eb0fca1f9c3c1878b0fc621bc9f48135026e274c4be8193041e367c3b4837713924a742c7856f12da4bfc38f9395044214c434789bc86ef15fc429931303c218c45ba431b81f2064c4be89d283bf0e5c78f41db872e529a0c9c733046e4bd4485840f0822104c0c989c90b1e4bfc2b781b104421c7c356853124ce26f20c9c733046e4bd4485840f082616d435881b5042a51c442d895b0d1e4bc207cc0d901ae247a050c1cd0186009c2f980190a9a229c4c4863b198a034c8ad400f83b602840c9800f01f2077c11a420b87ae48ca0efc0c30b021cdc11e85cb10961e242068411082653bc1cb89cd253a163c4b88b0d0a1903e606185810e6e08f42e5884b10de212441b84030d6206d442981df026a04dc11a83f107ba53bc1bb86e1072e0b5c44f820b27a603e45b6427b881e104c4aa87b91335082e061823d0b9621542d9840f082646143e9816711ea25820efc7370b02030c11e85cb10961e2410541db818602840c985810e6e08f42e5884b0f12003c0ef88db0d6206d40ed820b9c4208d20edc1db07be23220edc0c30e6e08f40ed837683bf10342088413253a163c466850d07ae) (q (ReplayFast.packedGroup 6 0x3c2fd468d84a6524233dc67b22b119f63298d088cf70b3c1688f768c9f17fc8a3464b8ae6173a199c5f906650a8e3a2920e84931aeca894245849209120b9c173054519162c78b4a8c8702a498a446f8c9611ba320c1471ab518fe0a38e4a8c7b051c67c45f7828e3a122fac1471b8517ce0a38e168b93051c6f245ab828e364a2cec1471a55164e0a38e888ac3051c739455b828e39ea2acc1471cc9127e0a38e808827003c17082a52471015e2da805688230fd4a38440f8bf2303a199c6970665100e31f94ea86e70e449c943138482543a175c73f28090b9692291cc84170a7c25041b1854a25dc17f892081770b8c8484017802e0dd40678375002e02ec2d6940d26f5058e07587ac804b14eca3783950416213200bc16301764ab417281b1004a005c18988e685cb099c13280bb245e06c420988f2836306c41338265017648bc012801705ca22942ac831285cb058c95680ba83630a9418280f704ce099405d922f12ca009400b80d30362245a0b1c16309420aec15c849e82c70a7c494829f05d60dcc2d9826704ca02ec91782a507ee0984131891711ce104c12487450366415483d82e502c608543f58401071e0ec6048829a86e70a942ad891685d70a7c1338265017648bc48a429f854a0bfc181898683630f4c1d840bb804a005c250841106e60c4c05d84a1054a06c412a82eb053e4bdc4b442eb8bea128431d841104c2099417541b186e606c42b0840311e616044c1440389420bfc1524373882212841b98375a8c212820d8c0bb09420a940d882ff12c906c620884a1054a099414f908f06ea06c4848437584ca09842508411054a0a7c1688fe48363121c1d840bb89420a9417f82650822128413082630b2602ec20184110942098413281b105d722fc7f241b185c60a9205dc26704ca0f040de80b911e6158405d897f0afe103c4a8821703620f0c38a86ad08220a941fb8263090e176c852908f20ce260c1ba82eb0e6e468a2c9c41107621282208c5610942099c13283db07be10444c988f28ac3128415282ff131d128648b84a10549156e18288a489430c1c496449f854a098413182651fca0b8c7ed4497828e38e2207c26704c609941e183c10e3e5392201d0551fb60b148344373819e0ec2189c0d307610a96189840306e6549424b82a5096222f21b9c31306e6549445e88ad061a22921b9c31306e64e3c393931712a2100c1b989870e82103c13182610536024c03788cf267a262a207c38f074a233ca97898a86e7100c18985610622103a0b1c26704c6058c1b9890f073e0e12207c3a7054a103c06c824704c2098c132938f05ea1c9c31e8721044608a498b895d093e0e3c1c8829b0126237a24fc74507e220f493094670fd615e429988170942127c21384550a5e15d44df89cb0d2605a42ad456186260c44133826304ca4e3c17a8721151225ba152c2a51341100e201831313a2549445c83111305125e2018313054a158424b88b88ac3100c18982a5096a12cc4ce4559915a22ac1e788a2892f12bc45944138826239c1e7891488270f341ec88ee8823245c4c783d512c9103e4968987079a25ba152c0f50c9e0a92201c313271e1c648ee83132a4a4e3c131826505ea086c2018025002e4a0c06985f50c7609841328f37124110362fa863a88071c648f043b38b52057410143b184c2099419883a19e4e0af47f2433185720b3c7a04313921224f418689488177072405d4235801e334406592d084171a440b287830f9621ec0ca947b0d5204cc9ac41b78c0e4dd20c9c60300660dbca0d895282831974003867e81f30f141e086272459038ea6293af2981035e29b80e281ab015430687a681870b043ab40bb84ce099436383c8804f1ff46de40198e421c02007c019001e23e400c80f9001e16b4736401981ae003c4b5841308224a7411a80bb004e0e5c00c800f018626ac2be8dbf2369006600c80d4804f006401380d5846a274c2fb85f3061a24aa013c0bb0e7a0ec406a80f9127e259c74f800f018608d40c98141109a21eca0286ab12ae0e3c01340d581f203542d681cd036d050600c80bb001e030c4d588f90ab226ba06ac0f91d3e006405d800f0762050418989ab116a23e446a89af01aa0cc44ab823507424f6c14083051285035606a87068283003c0a0820a8763035c007896a8417228411a831111c1009e1f380270be64f6ca0582810565006600c80f8841329342d740f981ae02ec00784110826064c4b589b5253a1ccc4d585b50d620c4c07c89970ac208244d740f9801e26d4209841101ae25ac94e89ab0b6a082420880f9081a0ec488983b101f2030c05d800f136a104c20880d712d64a744d589af0af6082c42486b10b6a1ccc0c9831310ae1914321889b08060ecc00780f90bee1a2c20891348763003c4d780c3017603e44da84130822035c4b5929d135615ec10585b50e66212435881930626215c32286430bee1a2c207849b076244ac05d800f1136100c1d9c67d0cf617bc6f743b1881a103c887431387e20fdc74e40f981ae02ec00780c3081a10442098147032625ac4da929d0e6626ac3588313135e0ec44cb80f911f216bc24580b924c60f7c49143b19d2a15841fb894281f3104c208929d135615ec061840d096222d4067848d0c5a03e44914313801e26d40a38209915e23e400784130822) (ReplayFast.packedGroup 6 0x234c6fa83211b66173c4648e1c8b9f06841908db3119e173c2b584211c1e484c6a68e2b0be2180c20b87f10ff61d343b88e191d26384c6ec91f71bb6311c6904321919e109c190856a91a7173c2b584210af216fc2de88d0919f173c2b58421034215e42df85bd119e37d4468cd370696141a467c1a10ad610847078e110c8e11246728e192282013c4678e13006610643f8881f0b9e386c70e92131c56180c95348cf834211fc71388cd8bfe4a9a2e7c56b084206842bc85bf0b7a17049d9801d0b9e10fc70845cf834215ac2108e0f044e08c4116821f1c3e352c3f787fb0efa1fc43a685790b7e16f49d98023022600f439585bb0b8223341498e190b9e36cc2e28e9305f6384c6ec847f1bb6389c171865317c123360d08227046208b410f8e1f114604f2464c513117a36ac9ce48c5819e5352460d2a91ca9229e1688984907708c4116821f044e229a190c29325110a861a8834f0405068614888c1088a06842b584e509fa108414a8579043e089c19f835103fa231412c92a91aa636ec7288e2f1bf63914726803b2776102c0eb866300b220ec09f8e470ee637643d181110e96378465f82a1064123162b584210af234fc6c28d99273e045c461c03d1a7123062b5842103420a542bc85bf0b7a23049d98113118634fc6c2803d0fde1fec3be8351273e04fa461c8c10b7e15ac21085790b7a4ecc01181130a122b740d08723044e0d441e292a91aa638bc01d81d7027e1de43ce938905b60b0472e8e531bc123061ab81a0917b144c8d648ab9ade36946c58d851a2a36646ce841b0a264762450c61f0dee18ea323c56b084215e42de85c12282006c2e741a18ad615e4118821f115622f40d0810d021e031c22880810a0e22842fc881683430a6445e8647084e22ac22981a104621cac17d8133071e16ec2df89e306e228549b78a12917b22ac395823105f608c42bc856b0a1e114410f810f29a9191e4558295117a362c73886051c8a191c3fd87a1007e35b245ec56b0af216f42e09141088a006c28788bd0b9d22fe0818bb8917b450400d8011117711242b58231043e043c0ae80d29173053401548b79c8e37646f048af8cb619744578d98916b184c30a8d8f1bb235ca459c6810bda4592457cadd1aed22b62108e60915710842b548a79c3e340c0c48d62914b18e42fd48a38316063467248899112319a381c6850bf515ae2b585bb0b7a1c0c59888a315d51c0e2b585bb0b7a1c0c2be8b931926228e186945e8e0716ec64b8b950b760c3461f456b843e15e411388a303f6033c38185bd0ad6229c61e830b148115ae2b5821f07d615e411388a303f6033c4528702914f087c2bc8227114607ec06787030b7615ec45348a9845a087c90b84510349229e521830b187d228e381856b0b7616fc0f8835902a2485c4278d33059e3672381c5bd17261c0c5cd83eb0ad51c0e2dd857b1729161e70185131bfd15ae2de85870e0615ac5cd857b172515ae11385790b0e15ac3818e3b26f6228c2bd88a594920c2c62248a38b7a32541ed8c3c8e0715ac45187031c75228e2dd8b948e07161c38188a30e4616ec1ed83d5114e155c4528c251bb252f2453c5bb0b7a3142381c56b0af2087c11381fd1a9239f22b5c2270af24dec2c387030ad522962dd8b951c6e0f6c61f48a38b76326a381c5c10e0615ec63684b114911c0e2de85c1148212c463245878af2087c11381fd0e461c6c38081ff0e0612141af81cd26f63524364847f0b0e16ec45388a90b7e22ac45288a2915716f42e08de918c922a62de8e3b1cea39f46ca8557059a2e4a453c2270af2087c0ff87230e361c0c23f81fd1a9216ec2de856b1cea39f42ab8c908ad70734113857926f615ac2bc821f044e07f42dd85bf114b05442aa45878af214cc2c385c50ad71c6c2dd85c1192e15ac2598c668b0f39d47268e7d1b2a181c01f85570b0e1072451ce770aae3a3a2b1cd9d1caa381474785631ced22862878d4d0a0d227e33b85fa913b196c32e86939ca22b746fd456b94864d9c4fb451b81d64a1425542118d264be4446851b0cc6084465f45698ad215aa44dc24113dd22363499506911312c42598c96910f2a2c29d8bd4907f14dc55e8535156d14de29b883e9103169c42741ef83de45d2153c65d0bfa1b5430a868110d61ebc08882a690f3045c26147538c061b4c3a991de8d771aeca47484f909e2b12034c06927e121ce0e486c726da13741e2486f816a18a4159485b865200aa429c0f30055212e0da92152946529a41cc2d10ea9182635884350862182424a888f107249f2000c001001604f2324c11709890bb632482ec85d71cfc17583930d22516241bd36d08fa4a72416c5890a82176410c931a83a300bc0e8400f801e360a414c00f2601205e00788788d7f003c35f47e3801e54ca0e1c00f03851f8600794b28fbf003c8e447d1801e4b423e3c00f298d1ee6007929e8f4f003c9a6478f801e48c2396c00f0e591e3600792ec8f0b003c56b477f801e4c323abc00f142d007e007801e8e6b003c6304713801e2f3a0ddc00f03751c2e00793e48e0f003c9f946e1801e4daa0a1c00f0285056e007815a8dbf003c8d946dd801e47ea02dc00f00b51b6e00791da8d9b003c8cd46b5801e45fa356c00f11111aa600791bc82db003c0b6416b801e05aa352c00f22c100ae007802a8bf7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68470785bb0b7a33bc323815d0d5e3614018860508d609bc36486d70f3a29947178865068619fc6fd83950e211abe2b5827f02ba001427e85631cc2068470785790e4608b438d85bb044e1ca42de828d068e0d641c58dbb1bf61c0471783c506de1b5c5658c0d0afa2c12235c03108d5191e2b5815704fd158e00284512552191c002856b04fe13f42b186af1b52343414680331bae10643f887a312a60dbc8c946afa552191c2b5800504fe139c2b186030d5e0a346cc88af19a600cc43e91c50fe21fec3fb81110ece21943b89387063e1b5c6bb83431b011abe30192a90ad6001413f84e70d5e335c6e48d6f10fa1fdc4328359270e1b5c6db46af8c064aa432385630d5e22bc669803310fa4dcc8e287538fe20e5485546af8c8e15ac002827f09ce158c35786d70c060d1c3a98cff19ba4e1c1b7886b0f7f044418f47538c0621f40c987f72716380a357c64704fe158c1a383591bee064c6754647800a15ac13f84fd034238ac30184e71c3a191c672887d0fee21949c386d71c160d649548d7a84ff0014228827e85d3107c3f88111022a1aba13fc27f045a0684394856b0af20ba42868add0712158c118821f034a173c3a98d4b199e3574087810313c91dc61ca8e988ea72b7425e81a10b7616f42e08771198238ac6fa8603083e197443a8115118648fc3f887fb0fee1d4c690811110ca389c23f8e190d02015c70984950b0231e23b8cadd0b7616fc2de8771022604542708cdd1c0e195c0c48603083e2b7c3fb81cd10ca523453247718f7e1dc43b987f1027a107c0c48d0c8f7f337470381891b211dc608887710d5f197435794148ee334340c48d868d5f180c20f8d910fee0e54961427f834215ac2bc82e90a1a2b742b184070b7a17047078d531cc237ec12f81150cba1abc13f8cef00aa062466c813d074e1dcc3bd874b10e2025444a8e5d296e391c04d80a31a4e2cd46f0427f822a06847078563052636ec306805906de4f3c3df880f04fd1abe6a985cf00760a5c6c242e985d2173c323c4510009173e2e7803d0066333a2e7cd53005e33ba174c0050ad613942b181a10af216ec10f82270b820ba47078d531ca2045c2e78d8506b607f471781d7027e1dd43af855108a239346778055031201d453384b114c1173e1748d53000a15ac2728e51022e0684707856308a233bc0c4877085d30ba495480050ad613946cc8d3f022e06846bd800508a2106466987fb03122b92162c2c5062d128e6cc8a211a7d0ba61ad84190ad61c8c113868909460d2411681a10e520e242bc821f044e07f43fd877d0fe2207c002856b09ca16ec2e786471abe353c6a38acb05d215ec2be855114ba2c7a323c0050ad613949dd813d027e06240eb845119d5173e0d08d4b1c164eec0eb88c28ac7001422281a10ad6384472285cf09fa13946ab8e69007a045c2b18d7d000a11143f78d568ac711140c485628b9f001422285cf1b1639140d08e110ad615e473886030c8e14346ab8add083e37fc3f887f7022a197408888651b2250541ca867e8c8f180c00284450ad6139c7348647083a1fdc4328359270e1b5c7194647888a00cc2b145cf800a11149548e448ac71144678432186de0c7a136c18f26e50016002914104da006c323804511750016136856b084215e42df85bd11a200142b584211c8a39ac13683211bfe4aa46c5835f1ce21a8c301865d13190506301836f028109b600283210ad610842bc85bf0b7a4ecc089801d228239146ab85871cd50016190856b084206842bc822d0b7e087c39485bd000a2b741c4826d03524ecc08985630d5e354c6fd818d0b9e0dbc6dd8293051a33bc6c28771a4fe4a946e946af8ac616fc2b584210af216f413693b30226001456e83210d5e161c6a346af8ac616fc2b584210af216f413693b30226068410f822d03521ca40028add07120c8495485871a7e0a346a1836f0b9e063c14b8cce8b9f16ec2df8a9d0d5e2a822c3c18d007a361a2b1c5bf0ad610842bc85bd04da4ecc08982031caa358c46181d71c7e0d6c4608d9c84db00142b584212426353432b826d1caa3a6c30184170fee219434086d71c7e0d6418ed2a91b3909b60028d4d0cae484c190831d0ac60a5c13692a91b51158e2138562863b001439481a1242608b456e8389084e0c842b584211bf639843518563064215ac21085bb0639158e944856a863b393414985c51b760dbc608426d8d46180c4c640058ad610842bc85090a0e0d7c0028d9d1caa1ecc3fd87a10ac637646f5831d23ee09b4699431d9bb237ac30e831d1d2d158e2b585790a0e14241a58562800b15ac2bc84210a12141c190800506be161c1a582930b9e36646c28d7719a64f040198e088b9f173c9548e508b9f173c6fd8cef2782063c02a8031278e209a2e7c03f0f661fc43fd881f0ece4f0454d8cdc8b0f15ac2108dc91ade36ec1a587b31b5e1fc440f93c0800b15ac2bc84210a0e1424213834b000a46b42e788bd0b0e39441b789530f561fe43d98e148b9f15ac2bc84210a12141c1a58e551c0a0dbc2e7841721561fc22e7c56b084239542bc85070a12181c2e740058ad615e428385090e9a1fc40028e550f66173e1af8d9c800b1d343f888030ffe0d2c21385cf0b0e37ec70184170832178c00284c28b9f201c3ad836f12a50c860d08231045a087c1138e1f119e) (ReplayFast.packedGroup 6 0x112c72e40718062001405e85bb0b7e09c416e879f0ef61dbc03881cd0b520304006813902fe1552038c44b04e21e7c3b7877b0c020b740188005017a16ec2de846b0d9216bc2718e510816045c2388e47125e2dd4038813c88e337646f088691c9911ae138879b10be180416292791bc2184c6ec8e46875b04fc00280bd19960eb4677845788ea33d43b88d0b05fa33ea1d6c13f075a332a09fc13f000e365400280bd09064aa472643e3800a38f405e431d800a02f49f38e7d1a8a2b747468c351c0104fe09f81a7000e363c00280bd0906069c9548e46834f001423e80bc827f037c00280bd0906001c222813f19de3614722805502063b7416886af1cb904fe003813f2552334a09fc00701be479c08184450a66001405e85bb0b7e17049548d8b00aa125451a8a391476121c347873d0d56369443f864f10a2090c2e540df827e069c72a8e83000e367400280bd01be34cc18e84751ced0c7600280bd05fa120474b40df834e037c72a41a7800e0c7209fc075027e16ec2df83a5109d04fe03a813f045a087c0d3413f8b7616fc3958231052204fa0d0cd771a7e36140c58c3481f7001405e8d991c9234fa06fc005090602f203ac21f045a03ec09981a519ca001c6bd80751146089c118822d043e387c22580de80eb00c4118822d043e089c0d08e0f00ea1d8c3bc844b1c3e01e45108e1c80f3001405e85bb0b7e13a442740758062001405e8079247a015403a8e1901fe1c420d0c005017a181c9f38e1d1a8a2b747158c351be903ee0038d7b19ca00c400280bd046208b42dd85bf043e089c6a580fb1c3e13dc2aa817f0896383c2228e111d321d7c3cc839a830300c432c40fb845a16ec2df821f0a6606b44278005017a001c6bd850101bf4aa470740078e5608c411685bb0b7e087c113829508ae001c06f8e1d01f6387c146813f85f62a3206fc29501be06840038e2b000a02f4118822d043e089c7248add09c613a46a58df51c3e383c4518c3481f7037c14a80071c56196c0d08005017a13cc27b8e0f1a96173c30191c5280e045c3f887f7244a207c43288790d021ccc07d842701c503ee00280bd01be0a540038e2b0342196c2798e0f0c06339427b85cf280e1fdc43286811a96045c3fd877d027e1fc440f8649238a1ccc0da88790d1e48940c081850fe620647088533198200142d886ab1c3221fc42882150b9603ec24c84b6800f115c39582310b7616fc14682fb000e0f8c5468d0287c70a340038cd701be34340d08005017a13cc27184f7088a173c6778cff199e33c408b865b0c06501c91287532691001e0d080df000a02f4238800709e613dc2228d6b1aae354c02a8603254e3572003c2950e5208b4146838b0342037c00280bd0e46089c235818f1d3620ec6e68e4902ba0d1c1ac85011d1e0f147028e3f1caa196c1b783ff0c06001c5f483e315f911c60c4846b851a08c439582fb052a1ca4116838b08ae5344294445783420a5400280bd045a087c323921c83430a5411685bb0b7e087c0d08457034a1554427883b0b7e16ec2aa884f045a1ca42358341071238143958231051a373417d852906de2a1c17f8a9488d716fc2dd8555109e347c71f44578342037c14a822d0b7616fc10f8729068e0d641c48457035a213c7028e3f051a37341b783ff17e1115e00280bd1c921ca439183470cee0d64130871b0b7616f490b81510b5e229437f41a18b7616fc0d085550342037c14a8e2b19ca001405e85bb0b7a48740a88e49089616bc70e8e0f0d92180c01984710839068614a8231045a16ec2df821f044e06b40d040df852a08c411685bb0b7e087c113846b01be0d7c0d2856b0343213c70f40df8bce11ac00280bd1a8a0a54116821f0e520d7c1a481a50ad60e247028d031ac63a3c41d802f01be395422b836f152d037e14a835f0ad620ec6b18d0306b638fc10f822d034a001405e8231044e120c06f8d3302123a0c0e981a08bcf11ac14a8587845a16ec2df821f0a6606b4427446b800a02f46a2829509ea140c27f846b19ca333c6778cff0b0e340a235c005017a13d427f85030b9e351414a8231045a087c113846b1c3a383c70f8d4b11463632235c005017a13d427f85030b9e35142358d5f1ca23a3c2f384f91ba6490a2f3c767180111ae00280bd09ea13fc28185cf052a11ac2f3805304da358c41d81171401179e14a8005017a140c27a84ff0b9e11ac2df85c108ae203c2c3875d0ece350c3a687fb247610746ab85df0a264e8a22bc40b000a02f46b1883b1c6a045c9128055027a179c2f185df0bfe1dcc74b874d103e1d2c23d84330c92115c73b480f800a02f4281846b0b7e17042c38d4324762a6c6ab4587822e161a235c005017a13fc2818d53023233dc3b98775103e1d7c27c855d278211aa3cec7b10bf51dc6002848101791a7e20284071c89130e1488dba83471084427411b800a02f427a81a28233001405e84f509fe395203cc03100a601e202eccbd0cb600142d88e410ac601548fc84c3086214f403a869f0232046c06c84b1048e01742e647118906348236bc023056915ae002856b01791abe00284870179191e27b81ac8ad713d445445639b32144c720446b869237ea002c56b084200120d0c0ff13bd00160028451034109fe7078dfb0526393c18f41a1800a15ac13f84fd0ac639842738e510cb6)) (q (ReplayFast.packedGroup 6 0x1a040d986091495046672685bb0b7e03042578a8e818316fc2e0883e80f3393400384490b7616fc0608079109d037e30685ee818301d473080071c1e1a8c523407980ea398400280bd1c8a01e424a8e4708f639742fe81a71a4e37646f080990c2a097400385bb0b7e06746a9808f006a030451f8c8c8183391434f80751cc22274289842908561e4c3494079800e16ec2df85c118c6319c29a8a4680eb001c00280bd045a16fc10f85c11a8a017472880751a4e069c72380790182112472280df0a66144c0d485031c9a125463140df80ba037a060c05d000e046c72a8079033a354c1aa8d8502fe001405e8d451ca2045c93f8773103e112472293c1067e37ea03cc05d00ea349c0d38e47000a02f46a28e51000e16ec2df85c10182046c72a844900f239147268513092a14dc63840c180ba030406fc0711ca9030602e8e0f000a02f42dd85bf109e140c6a9818d00f3017403a8d27034e391c00280bd1a8a394400385bf0b8211247228db91c9901d603a80790232001405e85031a8a017472880070892391428980c106a2354c05c85bb0b7e087c11381f91c5e074c5318b390a762cda060c0790232001405e8d4500ba394400384491c8a144c03a8e4d0a06354c707818d1ae901d600280bd1a8a017472880790a06354c08b803509ea01d4205822d043e05fc0d4813d06aa1dcc6c282590e96017400384491c8a01642614079800a02f46a2805d1ca2001c2dd85bf00e2395403c8d5308923914427834b033a09fc3e28293100a22f46dd407980ba01c472a85bf000a02f409980b9045a16ec10f82270b7a213c03c81910462397203cc05d00e2395400280bd1a8a394408b8133045a16ec2df821f109e37cc0d4899106aa361203ac09b013222da038c451000d0176227800780ba001c0388ccb00ea4aa4677407580ba001c0028457017901c602e8005017a01c42418cee80e34aa4003405d80f201740388007000a02f495480c109ee13cc6a98e61031201d2060c0072552030472680072552030402e8e610c0a04e400280bd01fe037c2438d2682732ee49ba80550ab9037e038800725520304018805d1cc21814137879b10be1e7c3b7876500f2001405e8e5d01be069c7238613088a546c7228e2f00aa3a646e981f7177205fc6a98b0101ee545a06fce5d1a4e11c424640c1889601e60038005017a01e49548e550906120423a80c080f301c41c7805d045a087c0d680070b7616fc0c7884f255222b403ac0072552001405e860526f2060400580552742157422085011aad0176003805d00f2230403a8005017a140c06f8071071e001405e822d0b7616fc2de86f50b5e29342aa40df800e017403a8079000a02f40fa85030b7616f406f81a703e616bc36480310b7616fc222855502fe4aa47178e5d1c8e3914726861305b6125402a86371d31037e003805d00ea01e400280bd03ea0d2c2468dd9255237847178e5d1a4e26546fd4079800a02f424084750906112c060407580ba001c00280bd00ea120c240847500f2030674b8e771a660bf4741407980e20e3c2b54075800e4aa402e8071071e15ac72a405d800a02f46a28071000e00c402e807909fe4aa403a407980ba14cc0038071071e08b410f81ad000a02f46a280310b7616fc9548075090611042408b9100f213e454d8d2305ba39ba03cc071000e00c43b1875f0ef21e6498c8d6719ee3a4203ace5100ea354c3b1877919ed017600280bd0a06017203ac4f91536157202ec071071e161a003c071071e001c00280bd045a16ec2df821f00ea06b46ce805d1a7e01e4281884e80f3001c02e8d3f00ea334c6ce8071071e08b410f81ad000a02f42dd85bf1b52213c45786a30a024f546c2405d80ea001c6698d9d000a02f4099805d00f2351456e81a11b5101e60038cd300e201d46ce818f00ba361401781331b32128c08b93e704da1dcc2f18563279501760038cd3005e01d46ce8071031e0e3c116821f035a001405e85bf00f2366467b87730eea1d3440f875f106213e402e85631b5213fc55f4075800e334c038838f000a02f411685bb0b7a11146c5840700aa01d469f80fb09ee37c4225817f1b0a365406f8da9069635dc12f811d018217fc6d286f5041103060198005017a030468a84871b4a193c20e80f70fe21d2c04a951681bf00cc00280bd0b7616f4301940701821fdc68a886503e6397c9c34075800e334c038838f000a02f411685bb0b7e087c0998189034a15ac2aa8da909e6138c6c28d971b3101c6003807101be01d42258d8480eb04fc00380711a2a334c06f8075000a02f42dd821f044e16f41f184451b1601540c281390bfe180c6d28da906a208c637a9344830b001c0388cd301be01d409f8d15088a362c02a83e31a7e10140168cbd000a02f4118821f0b8213d42718da91b32180c4579407022e4f9c9a487f10ff61fdc1618185103e1df44328d7310f213148c493871bb206d435887331b1e3654084809b0a2a03fc458874a8273485c0bf80c1063a3572060c0ff228d01c695480df00ea01c422583e31aa501c61d6813f01be001405e80710ee2349c06084f509c639847288605022e001405e847b1c8e10242228e4500aa0b3c49740c1827e037c1d680710ee2349c2e08005017a11ec7238231043e393408480ff088a2fb4722407180e2112c693407180e2) (q (ReplayFast.packedGroup 6 0x11147f4953908fe3fac24a8bc1060630e2197cec11fe20ab6902824b831e534203fca1100fe076e995928e82872f341818c5c80ff2b4405482af2842104416682d510de0ffc0a180f700fe0a6c766824b002201141448f8306da06240ed424b85aa0b3481c8ad107fe092c073828500d612b4819810f04a2410424a8c3b17de0e54553424b802e00ac14481c1065e03e203fc0a9055e005c020807f0eae216c07c414395a202a4157801702864c7402081bd01f2021442d414395a202a4157922d05aa0b346d18411002e0a6c766824b028628a40c48f8325d201140f380f900c60ab409c4143885a034c0b581bd2422018c0a1442d80220114a58828884972b4405482af05aa0b346d182170432086c07c80c11f060624514824b22ea004419182888823104416682bb05aa0b4c7f1901126563c92215d4f31aa110a6091802a8823400415c82d1059e41f485e932b1e91102e35f82d888130fe4194814f00550ab619782ad0055101e8c1938887e71afc2b743f1824e05f21f1cc13153e220a028c05105f653521d6c60528210c76167831c8733194c08082710ace12ea18ec31d0bc20e621cec6010c0a3f5218ec101006e4ea418e43998202026c664831c84d7194c135436f8d4a14aa18ec03716e90c06063802a85fb46dc23942d98c4a11ca161c6bf0ae909fe16d827985b23dd20e2c1c504db0704015425f83124d2a12ec02d2349096e10d92a084b3344c5284233828a054c20942318fc6313a116d2210c3e1232113c4c71461087e15481c525720be20fac1f508964422031c06700c601e2104c4af13d507d614b8295051a3c0c85e906900a608243d587a90eca1f540e881f51f761a8c1af910c84130a5c781828d20d2014c14a90bd031e08241b6836f214e0d241a3910d1f761a8c01781d10ec61de44198cf70a7e441428883af09ba34dc68984e924de18a4a5a420980a609e418082ff03b701ec0ed839883eb063c03d830b0739076e3ea8762835b079c03c41a98d0e003a0d3c53b0e7a532c8bd8da0834302c403c419f873e1cd20cec6ad290901a6034819d031e062c7bd419d9d8606347594069a6a63b2a002c00500d106460028dc6830b00142f24183800a1daa0c0c0051269053e0028be6827f0014338413d800a533209cc005229504a600293ea8237001433740fb800a1b7a06fc0050251016e002805a818300148ca40bf800a45c205ec0050e5d01e6002823280eb125402a881d097101c632988a680bb098c4524057876a0c8c95b40079a021a2a002c005017a001c02e841500ae037c05c8449018201d431680791a7e392403880be80eb03040038075052e369203ac0710182001c02b80df0892017403a8039000a02f423d80791b16367407d8d8f0832144c04d84950fe21d343fe842f023317a422e40df81be030402e81190bfe001c14b8005017a121c6d24119800e0a4c00384490236046403c8d8a823701e46b74119834e001c14b807500ba363c20b919d1d25037e02b8007000a02f46888e491a62030468a8353089234841af83471a5234ec68e82931a320dbc4128513033e34ca05fc2931155015e02b87ef00b9015e02b8007052e1fc43a680c1000e001405e8da91a8a366405f84511b3902fe00384491b1622f405f4057800e0a5c02b4079852e001a02bc0c100f2015c02e86030fe2101400388af0232369445a82931ade096c06f411981821d3403a8007000a02f423d8d8f1d2602fe1498d6e80f302fc003405780e2331c02e86030cf21fdc43287fb0efa1fc4088803d1cd601e47348add1bfe197461a80571b6a4d2203ac07500e23a0a060d2a900b901e602e803d0266105400280bd0b7616f425e9189270e142c73f407580f201d42898e7d00f201d402e8005017a35147248add1d1a38046ae865d186a14e49a44079800e11247334075800e0a4c02e807500f2001405e8e751b8a11ec0d391ad1d1634b43a687f1083501d6003809300e901e600280bd0b7616fc2d885bd093a126c03c884f110216a406081390e6e04f408c92bb109221543eb813f159a2b1c358811b045a16fc394838906320c8c9b48aa4827f08f411685bf0b621ca42de853b194a06d43e98c0707120c641919369185904f659c853b14c504e6658853b159d04661c785bf257621543f694a702322aaa08dce57153104662df853b18990306002822d0b7616fc2d887290b7a32ac5648ca1195a2cdc3588733036a08dc2088c0501820e241c78c4907e2076c1ee814f0fca1a7442b40c1846e16fc2de85bb194206d400285b106320c8c61583f3258a4da40c1879080f3024c00340758b7616fc2e080c118e1017602e800700ea114472a4075800e024c03a85bb0b7e170403c8c71157214e464040799c9a001c03c8e45017f01848a04079800a02f424a8e471bb211ec0d38de11cba349c2df85bb05962e7203ac0790a66001c00280bd045a087c2de85c108921a7c7228e4d0b8e046404780bf00ea14d42898c7d02ae06a42d485a7071e2cac644884b187501d603c853300ea398400280bd0b7e16f42e08c7518de1a8c2d485a702ae2c8c63b850b097a212c61940bf80ea398444e8cc3000a02f42df85b10b7a12bc25884951c8e376423d81a71bc23974693825d059617f430a863510ba218c43087af0e9a17bc3b7886515fe182c2168429017e) (ReplayFast.packedGroup 6 0x726166804500fe052e30f802705de037400b842505220daa03fc2cd004e03749ff804100ea2b4c17c847f0446086c03f80d30826121c0fe814b024a15c41d082bb1fd63b047f981c91fdd0e867629019204240740e4c1030aae290203fc027059a037417c821b248a01d424284570082011403f82bb1d82040c0228f7901a2121c7f981d713f627d44fb84af25ee27e203fc47f1d8a3f947be807f090e408203fd0190fde1fc43fb87fd106636f44ba845d203a48ec288851d203e062c2e2853c80830b340208027002e0a4ca29807f059a009c149945325fa0e8416a807505c2041425d90411fc2112481994690662144481c862923fe11cc23e81c9244112ee01382cd0526514c020931d090e104410d8df90825041606e82f680ff03a408280812a0a0bec01581c10e4201fa1d0c07505263f6c1d09023004e0b842278449202a405c2ff8cbf0f561fe420b4499815218a48ff883708e50e8603a901b059a009c1708449202e11fc80c833105263f6a198ce93100e1d6c65f42cf843637e2166d28f00ea0b3c1698f2f28320e8430f8027059a3ca4227844108963a94795932f02063ccc79784770c763cb42409549092a0cc479a42cd80ea0b3c1698f2f059a3a94081803300ea0b3c169802705c212ec7908053093112ee03a94190742187c16782d3004e005c17782f1084a3ce414082910c064d2c7928a1f19690b3603a82cf05a6009c22484511e564cbc03a82cf05a63ccc79794190742009c14984bb0fe21fbc78980431e420b8400b8cbf28d21eac2888513100a3cc474981251e5a20a416686dc897701d416782d31e42009c17087a3197d10961fe800f065e18ea167c0751e4e406c08082cf1fb6506401382e1084a3b14029849b29d240543ae844108ee1d3480b845d108d109603a8027059e3f6c79382e10892113c80b9015197e1eac3fc8424859f01d41498ec5059e01d480d8f27005a03f4a0c83a10c3e005c2fd8027202e4cbc02a80770eba1d9c3a687fd0ff612ec2f485df281e405423b901908ba336a25dd017086a10cc28882cd08b912de2e284b729ae1062167c075088a407ca0c83a10c3e005c2fd802705e20ff431d832f052232d481286a320010b3605a94b723fe11ec0e4c1c9236e21ca03fc72d078901d601384bb01ee0b44166807f059e3d8495490f12202113c7819129006211e425490fb0906442c220844b21ea442424a80750b8a130e1868c3689770b4416682b900fe42441678f61004e130c97e9101098a43c4024844f08f245d478190fb0906040c25d44c5a0d20b8430384c51e06014c95344c5889217ac87a44c385263c0c8808103255243c4024917508f2120c25490fb0977442c8808441089643d488484ada7f2125419844a3815203040f5806701f50af61b98a1c80ff009c15e80e908220af403f861f004e005c31d8091251e0a0c5518b3501524824238c0cd00560cd42fd441181ba0bea15ec07f0c3e009c1fe8017057a2cd4242863b090e104406e85fb05f60cbc1119209296a0cd420980450857143451244118c3e18ec01383fd002e0bbc178800f065e0a441958362865f1bac09e42bd80fe187c31d82cf059a009c7ad832f1eaa1104227844b08ee12049978ea90856552415e8f5f02060cc62e28a38865f0b3c166802705c2181c3d987f10ff61e8c3b3832f1d52040c9e6807b00aa014c7ab8f3b088a10ac0c782911e910cbe16782cd08923d5c1498cbf1e750ab62e28c7e80ff0b3419882b9090a421456982b9059a0cc423f90890c0e1ecc3f8874d00fe3b5c08182ad279a4d2c02a9087088a42340c7829120f901fe15c82cd0892421c749829320a9009ea6a847100fe009c148928f065e104415d82d51fea21bc05482af20723b347f0805301ee005c8208899154603e4251902b00921104225903322be412c749802b100e048c3b381d11f05128e19f93cd0c064142208c07f065e408c15f8fe529aa21bc2388ec5004e0a447ed805301ba03dc80d81630ca6305480a844108421174634432f80fe5354947932b08e20cbc15d8ec101ee009c208829126563f5c029849d80661c22197c07f29aa4a3c9958027052203dc2388ec51fb63f94171832f0937014c019849980ee1d743b387a30ff609f42ef887c88e30a64013446b805e01d222ed019092a405a1d0c3a105760b4c7914457a02a0aec7f34411890a3f9a197c48520290ab615c82cd15a63b5c08182ac80ff0b44166802700fe0a641488a1101ee0ab4437932b21f63c0c88090690062014c03b875d0ece1d343fd8e9321ea11043d990f0855b0b4415c82cd21222b4c76b90550062014c03b875d0ece1d343fd87b3210a11dc22090891d26421a03fc29902165352013c32f00fe009c5088411251e4cac8118ec510de406407b901b1132194c15684450896405c80a803300e910460488a10865f2844013807f08220244947932b05a23c0c07b8899065e111422590f5263e43c2197cf03240a092c88442bd9eb23d5c24a8f5a804f2844048832f00fe3b1407b8fe5057a3c9c15f9023203622641568445202e015423f9019092a009c2259014804f00cc03b80270eb90ab603f8ec508220ab480f442d9dae4814125908c865f0ae403f82d121220cc424292a9210901fe50882bb059a01fc1698f2305aa3fd420883ff01ba02447f68899065e)))) (q (q (ReplayFast.packedGroup 6 0x3e0a238cc9d16622b0c64b947519250ac615882f688bb187c2fd4457829a0d9a216c02302f910ae50d830f17f10c2e1878a2a857b002c1e5830b061a0af2212c1310825106605e83c902361a6a208c2e1054a0ff43788639027e17ea1e0c00b07960c2c186889b14390cc637386f101790cbe1ca8aae85ab0f7c55a41a5843608a411981a485a7193436e886705690b360c7845c845f0874117810e85772c6c1e98c1c855b0bfc57d424b855a534205dc199033601e2013c21b258d002e005842b004e005c139824b052e037405d94d5049a0cbc0fa425f82921b8205dc01701760524414424b804e09cc005825f0856005c15d829701ba0b3412594d505f620a417b82230436096c0b98df909761274241905b1dca42f485a90b100a62332166c0dd004e0a5c15d82730016097c215801705aa092ca6a82e1082220a417b82230436096c0b98df9097612742418ef120c243240a590d8857f3eb4778818b21c10aee0058149004e09cc215801701ba20a4462425f852a009a125c0cf001507d666894228177005c17d882904364cea005c42b004e0a5c14a800b29aa13cc06e82fb01e20bdc056821b004e005c13987130efe10940b9849d05a5002e947802704e610ac06e8bfd052a002c125825f004e0a5c15f842b09d203dc05d889903ea0aea15fcf03057e3b5a0facbfb004e0a5c0fa844b057e10b205dc0530936305405d42bba10a0afc878425f804e0a5c551842b002e131405493bf068e0abc3c7832929a22264370802b00f2457c21e8255088a2a3423884568497009c14a842b01ba2ff4139800b052e2a8c16a824b059a04161e386c50209092e0138297154610ac00b84c501524efc1a382af0f1e0ca4a6888990dc200ac03c915f087a09542228a8d1e2212b4870400ba65611fc06e8027052e10ac0638487090a22640b1825f00160aec1258ee51df63c0477c83311dee111434a92051dfe2a342e2946b17922b6c5dd42bb804e0a5c44c830305fe0b8c61c907d2116422424a842d088a421a125c027052e226407b849b216243ac874833121ce1114902824b21d9002e07b842b004e005c769905b20c6002c3c793411f15002e019835f068e41ac82c86030cba10649e6934b27aa1fc400583950f29097e55180f70856009c00b82bb07820d1c3c794d10a02097c28a8ed51db63ad41ff81d715f1145624d851284bf0c0c17f825e8a273e540c4907e8a033b3c82981891f0d13ce02391b889d3415415f9068898b02a407c82ae8987029c06944bb9c460ac41948d008973514c98e44b79da63e2c0c5906487830f04166c2cd061a2b02212c4b70efd0b4e21282d505a63d4a25bce5303820672251c4a3061a53e2256c18f03123f42251c9e7061e2ac224ec3e3061e2792238ceff08bb06247dc44579dca2c9485c443584ea036c08d8383032217ea215c28d004d10967a482d721790ab61f1830d05590cbe0a486e1020d0b3612f83030599097e12f8b1a859b2ef41e98af8855b050c1818395176d097e1ef83d318be480c60e419d8556041600b879c80ff32fc6e087aa80eb0594123853b25024d3a020c223043607f2013c027059a01fc020847900ea0b840828fdb2032406c1988441202d041624282e105aa3f8481c916906621104819404180fe04140208075004e0b840ce82d51d8a40547ed8053287230520ced02b1d9a3f8424d81032081052e081849a820b0b34243802700fe18c41fe8017020a187c59a841104460bcc0a58e230bf6482419794b50855052e208863128a6005c3e392e880ff009c03f8041059a01d4894814b090a11e424184a90882112c0ce82d52036408480f845d0ca60ab20ced0412072413c819904b092a17142618c7e829701fc02080f700ea0674212825f086a3b140a59022886b010407b807505aa3b3481584350742412a21ac07505aa03dc0208ecd088a40cc02a849c884b0674013807f01d24a1c0209129059a031c06780cd01ee01d400b84251d8a406c81190150066477c15f86530fe21fcc7f2881f103212e4249843508a601ac91d802b0a220494091901d273a3fe221ac493088a11749e18498884b0b54766902b0066109421a845300d648ec0158511024a048c8238fff1c124e7221ac2d5088a40cc02a8033279a01dc2ef86030eba41443a684fd086a14442aa419d80fe009c02080e9059a2a8c6b080dd05f22cd40638017033a0f14141847084bf01d47c182d51ef9072605484a325d101fe03f8041059a01d401381c904be0aec16a90411fea3b348ba810308ae11e424184a92072413c220844b206612b48254457808201fc03a825f05aa3b3401383fd059a0aec7fa82ef039245d42518f83005e4104081902b0742412c222903300aa1c22212d041092612a4997847d088a413c25b904a84bf072403f8041059a01d4762901b2046040c15f86531fca45d42c6807500823b1401383fd059a01fc81182bf1fca0bbc2518f7d2036040c0a5c14b2029072603f8041059a01d40138045009203440e482bb05aa41047fa8ecd1f0640ac081825f061a0e848258445206601549e68603084a4cbc82884990cd24882212d041095240e424a8a228743062c3f791d100f5097e4fd83d914590726762901b202a3df48118103029717fc12f8291200101fe166802707fa03749ff807f05de072406984a30295) (ReplayFast.packedGroup 6 0x193c17f947e8543002c07180dd055a0a7c243847f019a031c242816308a60afc1508636857f0a6c035923b11261bcc01542ad81c6002c1a0828d052e4cac14f82ad088a2a8c44c856322be0d041ac8047019e031c1f6802b0c724ab409884d70bf50ab600580e306b20d6c24382030c6d092e14694530efd081603482d1095a0afa071c0e3251d056e178829a828703940ad40e38122081414f800b01c6092c0a180c7019e033406e8bfd050600ac5fe829107fa2a8c8948555089605341868345066a04bc1f685a726c5050e06782ad29a2038c06680b9040a0a7c00583cb15462264225814304aa2d4c956810f07da039c37084090b7e48b443785f1091215e42c584d9026204cc0f187890fce17bc5eb942f062631020a1c0e3040a112c551822f0496031c06780cd02860a442aa94d1053e0de427b814d091200ac437828508e10de606e829f00160c3419a93a50c161a4c0c48378866b0ed41f383b706461d2420c430d86ce13d43438689091217ec1f692211559050e10280e300160a7c22288991546092c06380cf019a02e414d915f0056050c181c339069e04c2125c00b06b20d0414680e3018e033c06680b9040a0a7c06e8bfd15461114225889922be00ac098814316a64ab41f685bf245a21bc2f892550911050e299800b0796155426786250c9e0bfc30d40e3818e033c06680b9040a0a7c06e830301c62ff49328281050609d40158143084211e424185210619050e13a80b908a648ec2549275244211f418684d1029a1422071c20501ba0c0c23580c7019e033405c800b07962a34071909d071e092c321886f05360ccc0b1923b0286114a181c2550d2a146c087848301ce5132071d4d10172002c1e58a8d213a190c916886f0be2038c0a1c4210906537c19a40e38d8e002c1e584530912109c2bc91b5028645f40718c4b06062f12235c0dd019e033405c8205053e03dc005834d051a2ff41a0835929a22a8c1178899070a092c25e845322be11e424186950a422a3423544bd81ee11048ae8a8d04aa146c3374205a5624a3c048820488e3092c3494205853e033406380b9001608142a18547088a112c06e822f08e22ff49328281050609d4321802b0e1219cc2fd8ca3061911c6063829f019a1a9410285330a86151c551844508e2112c25e829109d20a7c00583e7274a1a4c125856f8d32067a274d4d100160fb4a848696897b031c14f80cd0d4a14cc238822f0172002c1e5829b22be00ac33985fb097a328c19a44bd89d20ce41a786e888e3037405c800b07960a348af8bfd06820d643bf813109aa0cd6312847084630cd40154205853e033406386a5040a24349b28b53255a1a5438b85790b1614b40cf84bd049615ba102c609045e03740668aa3053e031c352800b0c520a445fe94d10e2208c48af8c4f0a56114c015871f09960494097847909060d4431593a5074e191c1024711a9a2037414f86a50016110421e802b069e0ce409885230996302427487110c8e4272314c609045e033455180c701720a7c14d82750c524c2462784530e3e108423c84830aea0c32314c27501ba0a7c06680c70172002c220843d00561bcc14492650c861c2438887e30c52328c24485a7061b002c1e58471061a30fc6218aa911222fc2388cc090b1a31ca384c3ed0c920aac3f146f39a4a462a304c0dd019a2a8c14f80c70d4a002c1a6828d28d62ff4125860926ca2d4c95686950e2e15e42c5852d097a15be2f78c93166215bc4258c408c130a34005834d28d603745fe824b29a20d6405c80f70c12457c29584530efe132c26a847908d6191e323948a88d7314c86790d31f523bb4312846a8c13002c1ac8341079610f43bf81310996135430444e987da1b1432443ad8c561f8a102c4e90de6451482590af075a045410246f385a23ff48269049022a197444a916f18451ba628f81308dbf064431d46c7999a0c341818bc88d5f03143ef46ab875e143234fc6c729111a5e00583cb0bde32745ff889b18811a4e349908305724042349c2d1292919c631c855c8bcb031c067802b07da07042f2442d803610b2337c005087d196e1e483ec88cb11943d646598a86143a327cbe115f62f7c5f294751521193655180628c4b002c1e5830d060618940a18bc9274e2f1a324c0dd0e9202f2323c30d060646ac0a146378bde310417f8bd2855b18941568b1a8c4b0c341818af88c37002c1e594930285182e5a082d1290118262f784708b1b1ba42c645ef861a0c0c5e14233843608cc8b545eb8aba02f225dc34f031612ea2f4cf2f25523d8a2f3c0930bc5179619483c88bc70e940d245cf86720f222e5c61b0d8217ea29bc94b0bf5015e02b8536865f2fdc1978c5889af134426b85548b8f090c4f345c1827e14322dfd295079216f636285fa8b7728cc2578a42895b12b475e818d1e2116c68fa8ea3031a3ab2116c5f10459037e06f9206898b128c65a849d057a1314215458d8de602f22c3c57105ae0afa2b8d1f51d4d07de0fb917483df0b8415293ff03de1c4a2b7cc9f061a31122b5d32f1b9d159e0fb8cec898b0c2c29d84c48ac70f241f394848abb1a5c2fd45218d7e070c2ba45198a4248ea1bcc51906f114de15a85f1066d14561ae84ba8a03189405e44e99fa20b447c044c5a69e1f2443b917d1b350c2e3e7830d061512ee40a8f1305ae)) (q (ReplayFast.packedGroup 6 0x43a483180a3210919ee80b8fe51fb6028c80c466fa272425c89983a92159198609386cc8cb70edc2d74655a2324aa481e464f841212d455d4621802e07c40b044b194b232ec2588c86825700f49254127824e04aa15dcac1057650020c8c1910dca18ea043c0870279140631085008c9b447c3aa90428c97048c581420993da08244f445eb87f617aa321c3e10c8609a2324cf7303a63f3a323c36b1aca0d9a15bc0bd17fa0ada321c03700763c6231bcb9526462e6a31acfc71ed2074c87e46298e4e1c8433b870a8c4b27fc25a8b60899b13341f9461b96162ccc1e88b168c2f448c3aa904889a7134c245460b965227ec2588b3c8c1344643aa903c8bdf1b7417d45e5816a00aa2e7c6710b9b0374198446b99ce2ec2163c61308d5072616381c88b83001c33e400f8b0e003a2dfc0071db90b1630082c4840f1cfc10345bda71e20a22d8c5870d690c5600383148a2b1b0428a42278d86089a10fc0ed043d161ea9283748ae3022c042809106ea00aa2b3c0330dc5158e39d870e89b7070498540d5800e0352096c12d09b5152e27293988a43001c5ce44ad8cd612b228ed0090eaa430228dd43b0f710cbe60d832e825704ac03c451586560f0a279c6ab06d113a62f886270d3602f226bc6a50a59133e352851d00d9127639b86550b990fde1cb8b8e863729fc5d6839716fd017e13a80db00be19320d9c3f702ca06cc24e86910d660c6a262cffb207640d47f683a9203512b6334813085fb12b45bf40cb85fa17ea062c0c5019600aa25ed01f0eaa43b2238c47114e912ee1e787b489734cfc0ca44adaa1a2eba251c14902b200aa24ec73f0e722ed2238ca8507ba296a1d6cec50eaa3bd20a9c71f075905160a98145005511ae2ff8c990c690fa63e883e8885740343aa90c4884f3f1c81e913d123244c211ac43d0a41050e00b823503f904a619180f88213033c12691c715663344084812902850bfe3c68ab282eb05d417f43ef83e20fba204c3ed06460f221f7c3430cb509fe799827f1eb90fa60e283ec863f48a418f416d8d4a05b434d43d5887a00aa1e0c53b0cc1028e30b80a2876f0fb419c869e8147028c24a8b2f1d25092e046824b160e0f5458f43b58cba410a13cd10904f2412a1d0cea71d860b74778424b879a0f6c589408d87b20f7c1e98c208017112c2454007800e0234005824b076a0d36149945725fa113c1ba80dd05ee0ac471185cb05520fa437d841119da192a125c08d0496517451242bd82060e82125c0dd069a001c046800b1422128c65a83c105f20bdc10d80ed04ea0a441db8281057a12742158f3f090e4c941258533112e1cc42ed43c1811a284406e80070016388c1e0829107ce0ac21e0c08d000e28440058e230de20d3414d83b70f9a28921a6c08d051a0d341dcc0dd05ee53521a6c00700160d640468e2311421bec50880dd08224d8c512433582ca25e49a7430b8b6215c216bc9f307d90ae6437848a849747c415c8068834f08a414882fa80af02c4a2a4007800e015c2a98057074a069c046800700ae32d4005824b22b61d3c351867b06ba0892125c29706b206aa0d3c00700ae094c06e83b5011a0dd400593ff264a154c1f7822902d60bec04482910355015e02b82d71e6e069c00383b506160a4497e824a8617015c16b81a7076a02343a7849d05020bbe228829a85af069c02b800701ba0ed414692fd05ee092e2258205891a12440f7c58b1b9d069e02b808d0016128c0d3915b03de1d3c14c84bb1d6107be04684a3196a002c351818d0a2a19ea0d3c00b069a0a5c1ac82d680af015c003808d0a9a289202bc00b011a03741da93ff264a001c02b81a703de0a4417d821b011a175c0fbc59b144907be04682050945069e676856727f1015e146804709e60bdc0fb93f8800f001c1d2808d076a001c14892fd196a0c2c251917d073e14ec04683c10856532c0d3887f10a251bc0818a23095e28b2003c1ef012607bc12580571e6e03741da83fd00160a6c17784090a961544225848d23fe0ee419a800701760d9a204c08d288e28920f7c057011a0c2c65a824b076a128c1db853b053611448ad4057849603741da808d0016102404993ff264a0ff414d85e30356487c140828305f207bc00a804900ae0d9c2a8800727be47fc2f8842707d61a2a213d31107d9001e1f380070e9204f2204c24b01ba0ed4046800b076e0a6c17b84b9089e159c1f292d4876f023413a82810989092e14b800b06b20ed406e828d05f6096c04684a304960b5c1da80dd051a0bec07880ed04520bdc005945706b20d043bf81310896135c910848c84970234005835901ba0a3417d80ed05ee4c54078822928ae0ff41ba804709e6092c1a083eb02e604c43248749027e1a6ca6d8a24876b0234a6a4379827a170216bc2d70b0d0c4e09c829a861b173c1f642b581620ad217fc4cb0a5502060409296857f491c07380e5057e096a178c49909110b5e2d882d709590b46301860720e2414214fc3c90d8216f2071c88717a1023694780e3074a038c04682d1008a0a7c0a286e1248d0b46071808d04b6491a15fc1530e250a8609e813f0a15038e94780e300160a846b0863b055b037493283e716690a8604880e3054214cc23f8aa3265602e414f800b090e033406782c3055a0954956810f290a039c2f242ad8d8e50c400583cb0c4a) (q (ReplayFast.packedGroup 6 0x10c14d863b0e0e187400585d1086a216a0dec36b06c6048c12785a323ba4cb438b871503fe1cb40de920126664cac8a686cc83ff4cb40cf93ef019207fa21dc43b0fa5182e00384b28bd30f5c253867301dd12ce69a817daa02282c2598b8a816f446c954903e813f088411480b680db369c0a6817d0ee10136026848700da027c223952d003202942ccc2f929a9027e512804d08fe12142438543013e139ca7687de813f150c02680b9090a0274243806d04ae4d8c0af814d1b4e1dc40be839f25d202942618da70172095c1b1809f0ee206141c082ee803300648f745698c161b5c25a860b0f261b5a026c04d14490cd617d82b104464822193cb6306222d5a026c04d052a01342108375064e122c30e863b026a15a42738347066915a61b294b526c50c9e2a185a71c460c9c262d2df29a90c9e3a4828f03db1a6c36f81b987fa5352026c4210a8601b412b837503720e7c0f6848b009a139c0af814d10a603740b6c7c529a90136210848b06d213cc9b187950ad204bc1fc832b10da15b49498571009a104c3308079229a05b438086de83db06e42d381e8837310840368b0f0a660dd41b583630eae04cc0af814d091618740038451088a18ec2fd829b00320c9c13a87d3098a07b40dc44c58bd21e343a587ab03b20e5219ac6a9113d030625a888880db0304036848706ea0a440f48639003217ec433884680db030414a8451089611140608335091618741008149265a0dd414885fb00da1fcca6a43358b5a07a614782911c4616c4a6a41b99a6a18945298849066a12d410440c183d24cb40dc855506ea131423f80c90d4a53540608365050e18e409a859914a214c421e802b065a17ea143c28f1c461344167828681830ff41ba87c70181131622584c4909327844ff8335141d1e460038528898b07a410084c5068e454ca6a84d100324c84a2582f889a30a3c00744c583d2455c0dc855506c6112c245861d0c7604d4222937c83db0cbc4f284b507c507a62d68749051e121c23d81b90aaa0dd40f482731c4607b40a4828729a907b614787cd001e53520f4c37506d60d8c9e281ed03d21314228829b02721c1c42444c583da052428d87c7066e131415487908373150c938815d01a211fc2d4936308420dd40dc85990f2a34dc1b2932105162cd410ec4d129a906e60ae828f0e9206e410b821d10aa0e7c42dc69b0dbd21561b282c31a6d1f4687592a9203507fe3e881fe90a747fc05a886f26da52dc015843b265d06fe30e863a837307f40dc81bf09c1212e08181011d5d21261cf918b086a51aa423c2b129a920fe30f92e7256520ee5058bab06222dfa41bc18d031e3aea418c02f1ba64744a034829972a2d6ca6c8b9885e70bcca88451b850251aa143c4130dba0be20aac155050e1c9c28d4827a0021d5485845cb8b960f1a2aec55d0f09087e19b821f0511179625284a70e321792051d0f321f2423c0519066804f175401385d6904b43bc95490208fa703bc255437193c61f4c1b8481d96022a4c26b4465805603bc23248198436177240ac74724b1203e28387e709c120162d8929505e91fce17a87c924911fbe27593988fdb3ec40c58ef48bcb086c2ed406da2ae122c8a9806d0bc91f9e750850e8f23056435287908b7f16fc8138981208513462d884d105eb104c17a47df89e649bc3ca47d59ed603f478547d38a72284a2b3c0090acd1f3e3c88788884b0bd4111822908491f36111821b03f1038e534948b060e038a3e4c2f70b620bd439387210826048c96c47c588260be23dccec90eaa3c123dacfbd0eaa3dfa104c209157212cc56c45698ad21e52328c651017903be07788528f57446c3aa903e80331c6400c47959af20da209ac71702691e4e25789f48f2307b40f48078898b07a40ac80b700f10ea63c684c50eaa0ea205bc0b70d491e3e35487008f1b406c3aa90ea8ef71c5c3bd45638ac601f23c4c0112a391dee38f87270a6d0ea684990a922260ea488b477980723cba36bc60b13f212cc593425984b20eba1dfc627077e1b5c0c043db8d7e15da17ec2fd07b6316c1ef8b1887b70f6c1ec8b3e8dff1aa437f465f96b62e641c98b78834302b40d0409d8cbe02723bac01528811dce0cc8771829e4ba216ac2d50ee2297a16ac3d905a9014600380508e6b13d439a477187b629b23b5c4f70b5d009612180248ec727845078a0b245627fa1caca5d15fa297c1ca8b1c8eb700e43504239847227aa3abc4f709ea0daa3a9c033007e3b0a3a5d0c12552402239bd0051fc640247ec80a3200d1a0e34185fa8e6b04f4345472f820616fa396c363276e0daa395c38306c11ca6085872389061a52293ceeb03163e9206fc52701bd05ae132804501524efc0b580c08e3710f403647139fb2401445e900a8e2329fc9ab8a808e1f3c2481e913d26aa41ca384c10b019a0c02374d1f3255d0e2e2ae838a8dc7142c287858f1a6d1b1e068802a8a7f232c29f46c3806600f475b46c18846033402640bf817e0eaa35ad2270a5d1ace26a83d48d3f163c935469780aa2602349c15f117119f608190d48c371c2c0b143d78e161292136c3c3078a0aa4136428f8be218ea13fc67d0c3631141eb8c1884f309e4147827e8cfb186c1ee83cf184d12c6258867d14aa12cc641467d895e12d451e428f85be0a3a1dac3b51ff519ee33d875521ce) (ReplayFast.packedGroup 6 0x1a72036c0e917fa08aca824019819601b49478291090e00645fe932b1546121414a839f0366480c0a941b38a2a054e27985ca80db4a3c0658153052a005c148808f01ee0e7c1b481b300da0b4432682a101c6033406386e30c96189401542a181d20cb4195950480db2a8c06680c7002e023c07b84790906108422082c300da29441b781a3000e2e1c38741b391320da406780cd018e005c07b844b088a457c0158329025e001c06e85bf0b962ff4a9c8623246a4d8c9d281df057e11f40d983cd0cf5054e066801704aa043c370829505220da409782a10d2a120c0a942a18896054a14fc29f15ea192214fcfb91eba075488341b1802e1d1c37f4153944e172a065c29101964a3c5518899018e0334067848708fe12140a9925b0362315c2e541b18c721b9c37892ad011e11148af829f0aaa03740d88536853f4d8c32c94b5053e103c09f429f8bf600a41dd41539c46521418640cba51e023c14f92ad1132032c299815318ae10920a9c5330906110435a81a281970a4414a82b705420a7c15b92ad019e031c05c8291011e111406585a708fa155406e83e717fa16349d281b102a5032e1e5838f073e032c2e541df800e2dfca5f8baa819712249ee95390b8e1c543988bfd1546023c9568b0f0a1a196400385ef057e10ec93181df08ce2474065893312b2245a0efcb7d03be2e9a15bc2910842172a150c0f705a2193214fc0cf019a031c148808f07da0e7c19c86ab0e920b64299830308a60edc23e829f0cb616bc42782650d664a7214fc5331546142c26d8533011e001c06e82a1056e2ab414f83d912650ede299850f0b950c0e047842108490b6644c8aa3019e0fb406680c705220a541c7808f01ee1984168864d088a457c16c847d0606196c26a826500550c0e2718303000e128401542d99546033c063848901ba0ce41f68bfd2a7221bc1e483b705b1198621086608d570954148869da5ee172a33ac255251916fe3dc8c2f0b7d077e0ef889b25a50eee2aa84e1077507d606781f48cc3001c31b45159c46145231bc63716f1189621e862488d31bc4373846888772eb421d8b7e8c9b1934954906f26ea3c1a326d0291fbe520c76544ed80460ca472943d9918e14ec49443d392622e021e6c4af09da0f4c58483cd16290f4e1e983d9182d06ce11b8b4f17022d8c5d88b71176606cc5c646258d4a457a15fc007057e2b9a26ac5af0aaa135494e4623811e1c4230ed277170917be003808f29a50c1e003830715c20f3c5a2456d800e15b22e5c00701ba2de45cb8bfd060e2d222e3c6bb05b21bf226dc5230cda1a6a0c1d51118f6060a096d385025a47b2128c32909b5023e04782508b771c948c542bf97422bc2128c251074a50cc15f456d96e62e5a168c2d1205914ae13a80db04c6173431c877a8a43098c035802a8a2b005c2e544ed96ee2ba41e78b6a89d30d1414f44d78fc614c2262d16d0989133e2fe8d0e899720fc71144c98d560d920c8c71f0e2a0642262c5150bf505f6576817c887727bc60f8186848b091421d423f848a131411f8a2a81df08a409880ee847308dc11c44c5848a10ec55740cb8d3e15b423380ca8953008c26584d68917037451b94d488d318e429b445d88720f5a0f4c1e908ba119634283751149117651283a503d2002c1a786fb0a1a535406e84108877091c2e3441985f603c420c4435905229e2214c0072759106613682b087f3163c23443df888a14c2051c0a321fd0f1e3f781308783212c3ea43ab98620daa04fc09f0a550676132819c86771d1c92f432d8b0e17ba079c0f325ad0bce31182f285a7099c214428784ca1172108c1690421080e1fc841883ff004426741538e4e054a0f6c62309d1050e1268142833b0b4c4af4105833a04120d4c587035106f6195826c82fb2ebc5d1857f15dd01b61eb84a7065a03ba005c33b001601362108a24801707b4005804d08fe0a1c3ba806d07560dac1b494ed052207fc2ea95490bae1c5438c828f042e086c19b82fb26560f1a036c287009a11fc0f6800b00d905b61ef856880db080c0af92eb0a0e1dd405c809d02da095c3b8817d073e01b4292829908a505b62ea871902d905f697480a50172027412b8771000e06f45ce846b02f649b40be85290e950a1e026847f03da002c9fc8286843f15c4229404d83da122c30e800b009a552431d404d83da002c10f8291009a0f04212c00717110f0600581ed043e0a44026848b0a0e148430e8375099217ea026c007009a4bf4a6a40c1a70203042dd43b38876119210fd4d501ba0dac1b18a2502460dd4283815f0cea16f41408283043e1a4a0f6c1ed06770a3413980dd29aa0bec17b85bd0562088c6428e2283db07dc240847b001607b42d381fe83db121c240847b0af2002c0f6838f03fe49c400381bd196a535425484b30c9a1f4434e82fd078211c20f6c48108f6002c003836b03da13b40de8b9d08d646a4a1e879109520a2e259851c850f0ecc0ffc00703db2e240dec04d09525352026c4b30c11002e0058375009a1d1c2d0878e8017112c005863b0c3a06f48f7848b03da54b49ff94d483db06f4005827306ea0a1ca6a41bd801609cc711828f009a151c2a6858b09b206f41a9833b05161094a6a41bd809a1744147854703da388c262400b809a0dd40f4828f0a8e15341b58363278a048c0de93d70756))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc07d40f98a8203e211ec23f0b86091211cc23d047106b602280d303d604fc0d6421184224d821a6c09106990e560b0881c8717093435743798e420efa16ac2d508e10ce679287551e950cbe2a086a6855b153c36d4265800e10d20edc09103b60ff413280191c46024408581db04ca0cbc027808f033a0ab41b5804527ad0cce243928e865f18cc0ed42659c46187c1328702865b03a4196430784ae2e6c2c08b94856b00c401d8eba845716a4020419b86ce07941d7405984560ad47df80591faa17fc20e87fb0ece066c75f83331f0a0c1c7e9822b051a0a541974333800e0ad43aa8fbe865f3e3c27c8fae84570ad47df803304550c1e22280591faa0ad47df8fcb0bfe3f040cd8ebf006621f402a87fb0ece0c1a15ac333065e066c75f84411f8201547e58103052a3e1401888bf00ee177c3ae874d05690cce19784411f823f2c0cd8ebf06660a547c2433380aa0e7445f42b58866125415a432f88963f4c0cd8ebf1f5e063c0d58fcb000e0cbc08584851faa194c540432f9f96066c75f8103000e112c7e98faf031e06ac4f042f380aa2ee215ac4771f8908ae75f819b83360a5c7c2419b889e4aa47df40599f9601647c78293051a0a4475f8f851f5e066c7e9844508963f047df80550671016615a844b088208ac2278fd31f82201c75f819b00b21d9c7d782951f0a040c0188076856b3efc15a8fc100b20bcc3ae8797065e3afc14b839b1f090cbe0198307820601da179c60d00b21d343d18e93197e3f14170886f1aaa3e6215acd690892111475f8fd303363ebc00c81e883370e3c0378533031e06ac003819a845711dc2208fc51d263f020cdc19b1f0a3f2c037810313c2345c0858607090a3efa0cdcfcb00de0a347c7800701ba040c4f0810b17fa4cac53782e31f3104663fe874d00aa125408c843282a715342a1815d09f613dc97480ab09120ad431c80a5008a04fc0cd8da7098613f4273837500160d0c37886e70456054c33885eb0cee1b7432842b582ba13ec27b92e901561224022813f033645d426184fd001652141f742a58d4a135a115c6292a1506e614681b9008a111c1af87c929a906e60dc94d482ef05dc1c241b986ea07ac09f81e702920d1c1ac80450372032401541b980c6216411585bc827f04fc0dc41f9a7be0ad40fc4231811e0dd402d87a6845f129417984a681b71d5476190050d2e404a027c0910216024444c8aa3009e1c6406680c70de2005c084863908421d1c38e87150b4e023c2fd80190666036c146819d264e29ac26486930c4a457c2228007151a14a4862905f1dda4354614814a81b703340638333154611fc0b180170536036c9958e53050608c41e240db9546023c9329203000e077c294851d104e0c1c065409d8a0e148c407404f81b654a42d38091084218e41c582a502124a3c063847f013a4a24299813f009e1adc2fd404f8bf600642668701079602e407b80dd07ce0de459a869306b2013c117873703664aa45dc8ee6845f023c19783e3072a1d049318885181631541c88ad4827f0244117409da51e02e415286390842169c2228c570a0e1aa42fd80dd0e0204fc1ac809c87ab180c34042a5a51e005c373826101b60e2c21085a7012202e423f82a52512141c06e809d09b60cc2152c2a505c217e4130844507aa46845ee809d01790e2e31c809111320fec00c94330715036e2d3826304ea1ab406d87010b9e0a3402e809104c6042421085a70d5a1c041e5827501b654a4047810b08fe173406e852b055a19b4587837902c60a4428381330a66001c0ef85ef0a52147406584b924ae20f21eac5430d350c1e18382ba879b07141e243c9846e08ec53a43bb8a5a10fa1dbc4c70b124db21bbc05301ee305209dc1d702750d4e273920a867b1814137c03104dd0ce630392a68337066c047877286571dbc8cf430385c62d3a16cc08329a90b3e22781e8857f4cbc25942b789520f52158c66f21fd0a7e38b891a84db1bb409e85fa80af4f7c02b81fa81bf037c03c42438a263b620ffc201053e095a0dec243056d020e04180dd0561020e139858707fa201415481bd0e4e1c6439086dd23de0bcc342832b07ce1c0433b8d01052a09b44d685a704420d9469e87cf010607fc8f441bd900a16f40e084ed1a02388a0cec587008e0b6415f8b350c3e02a435e83e7037a18c4a968487033a0b3a0dec283037a17ea167c2b10b7a0bec1f282ce85b30a3c711828d0b610afe3de848701ba011c9ff82f90f8a54b410d83eb1bf1095e12b8aea854309d497e425784ae517452d425785422bbc12b853b15e5095e12b8af2856f151c21c9339103212aa150caf115ce0afc188890d13e1095e578873b01ba2b9c15f831113e22ff413a8281112e2b8a121c4390e321c9c2a38a2e832b14ec12183770329010e0228043021506ce30286072195061686292a92019054e12b818481f31624263882d0bb21c7ca7a40ef844603ba012c73d004901b60368baa81972ddc2578b8080db519c5c040198032032c085848508fe121c06780c715460a441a9834f067a005c03682c301f2172c00b810b008a2264047814d0d261b848af810f088a095421e8a8d000e0afc0ef8617097a15f415d830716f9032e00c810b018e22641488353069e005c00380cb0b96023c07b86930842457c21e82d1088a2e7432640cb84aa) (ReplayFast.packedGroup 6 0x35c43d940f98b6e16cc29e85b50b6e20bc419881f0fee2bdc25f40eb895216aa004c3570be5000e00180eb0c7e164c2ff80f9082e1fc43a68437052617d2001c0eb005216e42da85b708fe18fc2b080030bc2177c22c9167085d000e2dc85b50b6e000c23484310012116a07cc0eb0c7e18f42ff9437065503ae22780290c7a0cac24284791002164c2508560806b03e438b80ea8053167423680290c820d7424b8035028e26642d5414788da00a41af86408053167401a80390b6a16cc0e08593005217dc19c91de805311b40a3855b09d6167401a81c10b2617fc33485b90b6a20242b0856522e600a48e584630bf5070623681470ab619a40e084eb273507062ce8035007216d42d985f703aa160c4228dac828f167401a94f110421ffc40688430fee106c2c985b50b6653f42b0847b29f617da075c715038100d60ec859d0c7e190401a80eb0bee07542dc85b50b6e16cc2118147164e23fc59d8b3708c208d49724147884216e42db8b21037a2cb2075c4750ac253f440887a10902164c23686410b7216cc0a380eb164e074c138849706b616aa075c47508da0e64936843901d61294aa183750cd21c2a1ccc46d09fe16dc2d98c8c828f11b427f85b50b6e162c8df81bd191500d601a85b90b6a16dc2d984750b2e168c21189c718f23284a9085e8806b07342ce8641006a11b42fb820106b60f942d5814708ee0e642b041478b3a051c2c9848f213209c48ff879f0a0a17220ecc59d03b211c6220863e83b3156431f846d089e18f4195880310022114406847129fa164c2b084750bee07641ae849683b316d42d981d90db21612254c35f08d912864069502893b062c465853c886f16e42db84368733026c2dc85b510820e62238c47729fa1582234c5b90b6e202c3fe87510fe24ddc21843998b6a16cca7d43398fee0754a95432b8b7216dc40d42f38e9e042c37482f308821084195900906724042195c32b1de23bac19cc65314890cae19590d100aa3b72195c0310c022ee48a8800900aa1e7c866832b1e990bce19c843d05e611140c284690eaa432486086010ca60e6468b853b14ad11a680190110bfe159c60a444780aa22fa179c2f32006401465c901085e71d5486490bf0c020bca21ecee70eaa3b0a21dc395289910d604886c086cb0d94a0b440f8ada023c48685cb04ea0a040038a79172a2d6c4488b9887c7113c1188421000e042c1f183fda7da281a1f1c3a517110efe941821b075703742cc42318b421d1c22585d4827f04fc11840df827e037a0d0c13f034109b609f826c873704fc2344183827e060a189c13f06250e2e09f8734848b04fc1224127827e049a1b4c13f0dbd0d9609f838a832304fc0c84331827e1402043c13f010d0c2e09f8330856704fc2e641ed827e07b209cc13f027102ee09f80ba80c704fc0314181827e06020a7c13f029d04f609f813c84d704fc411411b827e046a02dc13f00b502f609f80bc80f304fc03c41c1a636131ca214005827e079c25181eb0009056e80690e121aa09ac86940bf8d16117c185815b027e02a49ef87b110ce085c11181c1017e0eac3bf8081088d056e09f868b08be02a415986670cca0d6c0ad80bd0e92243451242f182020bc2185c08f015252b4054845f0566023c1858447263a1a2c09f81ab02b604f42a987488617117c9ef88670d15092e125830a862b09044db430b84ae0b7625d861c85b320dc62942ad84a60ab2166c6d507c508de44991872475027e37a84f508f613ac28184ff0af2163c2d484870b364a3c316867903d218ec0cb861f0c32027c224823704870a3416c4237800e095c11c823714fe29f45408a8513c21ac425a849c846f4524034830b0c861d543cf82430ede02648eb825d1e09027e9478375094a114c14b808b013e001c2598b9d0ca908be27483ec842b0da414a836482034cbc437822e80e308dc7d88fb702023eec1668fb50c2608547be844f00e23ae2166c2371f6211e411b8fb11e2e0b342278eb8859b08547be81011f7609c40808fbb042a3df416e86010f3e1dbc7db80ff233e00245dc4215846e3ec410a81011f76113c14a8eb91f3a3edc3298103089606ac16689ec846f08dc7be803f07361e7c3fc810123be3eea11bc2371f6e04047dd85ff10fa1fd442f87fb0f76194c081800702023eec18a91991b960b847c9886f1f6908567db81011f76024475c82151efa042c41c80711f62184c23c8fb4842b023c0808fbb052a3e74003865317022a041cb8bb082030854080809127f9040610a8fb7077e3ae42218fb301ba001c24284771e2e3ed425281010a2d0efe00381030593108450342159f624aa47be8215046f0a5c75c42159f624aa47be8fb702060a347c5805309360b8c9e682e11f26180c26582870cd6016200cc13f0031073e003808f0a5104ae13080470dc203a40a6856c822b1bcc2904097807a101432e8115077e106c6c8812b0da21b2c3f887f7046e073c0888865282a50749cb8165256a1a443ed87dd0fb21f2c10a888f06f6025c3088276854f0b2415343fb8206283215ac61505690fbe36a85fd11650f8e1df85ed099d0f6629c8c34877f17f4340924108350e768ff886f135a15aa15ac6530d4100be15a8f7f005e3b2203dc18900f50de601984f8825b152409642458e2a0de20b5c08f02d508fe048928881f7)) (q (ReplayFast.packedGroup 6 0xa44146822104320a4c0b781ff0625080615f851c83ff023c0d58225088a112c9978007051500ee01e803b1d8d07de2a19548806b162401a41d982e2151495f41d5a9762d420ddc1bb06661a520ddc1f70375070604991e8837755242eb821b1c460eaa0d2d23b0a4608da0d1c1a3000e07a42408421060e07a424281e9000e0b2416783c0834707a4240868d027e5354711948500161344111830c8307069417d412d800e05f2026c04d0842103a08cc7b1258217ea079c0c121a90356003865307f5026e601920680b33e9406a8f9f01363c5402c84791f45016606a8f9f01363c54024845502323eac0968485089e112c7d68eb703563ea422085c51f4212540798c672a9231b4369805927c24e647cd8fa7023a155c26040f3a34203cca0184a50bca0dd4015870b0ce6068a096c0d508423e7a08cc0d51f3e026c2418f148137026c75b80d50381026e06a8f9f013611dc7d6865301fe001c05c928f1419026e0038fa3013609743b480d51f3e110408c8fa081ab06ec0968fad03063adc06a828d033a3e24995810317b6126a06ac1831d6e3c5407f828d1f120354a41860300b106ee20a81bb1ef504b632981d51d6e04b47d68839052e3dea0eac12d1f5a040c41c913f03aa3dea096c00703fe3e440ec8f152656067409641ff800e04b40ff81831d6d07fe003803303fe0ad47d641ff83b23c540ce828d06063e220ecc1831d6e02e4085800701fe28320eac28d1f11074e37580bc8307060c0e0c44f1f3d060e0038297025b1d547bd40d584c20a347c4800706b63e741a4827301ba3e6c06a8fad032210642658f91078626a206ac349052e3adc1ad80d502063e9206ac007052e3adc1468f89227e3e7c220844b025a3e947d08fa90ca611ac06a8a0d04aa24347c88aa31132060c08741bb800e1d547cf41ad800e085c12683d329ce0aea0bbcb8f14ee0e5c5bb415b850a05da094d33507ca04a20acc00702b243840ad8077052e113c2154077a0be3bb402980770eba1d9c3d187fb197e09f486785df088221f4862407780ee53a40198f51090a43120adc15921c20a34149900d1dda00c40ad807700aa433c220818482b700c4003875d0ebe1d343cc83e122a243142ef8441219e435402a8433092a11dc86941598ca643520a3c1db24c904fe21094aa8277006414d412d889e538a052c0a50fc903e61e3821481d7283c4ff80291415037e00384290502197a068d1910589031613c81fe81870dfc1c1829a814f118c1eb409789fa1552020c0a700824ac42324041814e1a2402040038006025a052c0030eb1018e0018856808316b4958837507d64b2c06f8041073e4fbc052839f0b5a0fac9658bcb018a4b849d292b106ea3a1c3c286b90c5602ac068819e8083029c06f83eb0b5a4ac407c806306ae0104096806307d616b40538357008203e407580df018a4ac41ba80c3075602a49d282830d8d030e00e83eb014e0d5c020813b0511018e0538007018603e42d280eb01be16b41f592cb018a4ac4031835f0082535409dd2d505f104b6a8294d480c714a41ba812d03d6079c0a480c90946016c031829a825b2e247438361075e10ac1ef855481f3029c34292b106ea4b342fd82ab29a903ae00380df00924ac41ba85ad07d64b2c05380c9033e11e406280c30b4a2e2429480eb06be0a5402087ad0966112c86a40eb814e037c02492b106ea16b41f592cb0192067c06185290b4a2e2423c80c50d9203ac1ab80410f5a12cc225842681d7112c0ad40df8b5a0fac96580a7018a030c95883750b4a08048ab800706ae0d2c0a4815917120e24294849108960ecc25990d4818b0fac3c040c387d616b40dd40a78b5a537495883eb0376002a052c0c9094500a64f0873d0a760e8c501853b109a00a4151406193fe27842e187630053170ca6a84b305422242004ca0b011e29fa001c0031952127a001c00308da0d5401485aa800700a42d58009026603e429981ab000600f4236835b00c2338c674818d07fe2aa40528cfd29e22fac67b40a581f2002423685b50b6613ac682813b03ae1ddc421858280c30024001803d0b6e16cc24e40018a7a20d43be876700020742014c0f90c7a0024001818b028d000e00185590c7e002401485b70b66110c31e818b0a7a20bc24284790ffa164ca81856080130024238806080cb13c4549406180061562004c533000600a423680090cd2190402284f1241601940528061029e029c0b885251c6207c454940618052011423684f1014a19a490580c506ea049401583570186470409f80610259030e0628375008a02949dc8a930bb2001438b8c4e814f00a423684f10cd2482c06281b9000616e405580a90696053c2928d891bfa378c0618e62814b094c1278a9280cb00a423684f10cd2482c06281b906ea049490c804500ca029c10b81eb06ba02940158029015616cc12482fd255235fa052cda700510196014846d09e219a490580c506ea04940228003014a00ac0328558814f00a423684f10cd2482c06280df0442029c0d640df805211b42788669241603140dc80450a66000c2d9807901be09ac0bc8525072a03ec6c481f11bc638c41608b94818b0494022808f152618840f381eb018a1b840bc8078801319040e0846d01d6063c00441c18c7a03e600184490ab103ae075803f01f2156a0a3c5b70b66) (q (ReplayFast.packedGroup 6 0x1162a68694800b052402281f1002e079c0f580c9000a016c03cc04d08a50116064815300f205442aa81f303d6176c02281f1002e052438c81551189054e0a981f103e6079c9bd4079918a01140f8801703ce07ac3e3807901921a920ccc5f10d360cc20cac03b03562e220aac02b050616f2070c18101c1035637580d4802300440aa417982f21c6a046c08d05b9061e28c81a4830b001c9c4412b825606e20c0c0090bdd00d62a0803482e32e2431b416f8dee013a02bc05703f1057e00b84c482b30c8c1c24157851e134a0a5c6450e161afc34f41398e1654e2093c0a916dd017602e828f29aa010c0078413029a289202ed4d501ba010c00b812706961a14372805d0831049e00581571449049614683b8822b445c3aa903a8087057c0214105804a5352021c043144902ce1118cd1075502be0c08366806f02bc01f80371ec502be3bc902680eb02bc0598078805351ac08a8c4e804b002465a80070236002406d838f074a0e7c14a823d01c214ec0748029004a0f2c44d8b81096a204ca2840258012001c03a802504ea4bf425940e9800e0c9c4ff40e1800e513c54040db800e20ea00ac4db0a11002606e8bfd0522002400a80a18d12103a00ac04d01ba2ff4050828d028e02440478007001214a417993ff050603dc2c380cd0056147420785a701b611143f3400981ba2ff41488091000e002406e80a101c22ff41419265028e161c486942902164ffc066802b01d2112c0858aa3088a0054a9c812509320f6c3b5848881d30a0c066802b011e00ec5c48693002900260488007011e042c05c80e915061a4406e9265053a2ff413a80a101ee14a4a148a75150a095c16a83c9294e1fa43f587e50f961e2c3eb936106f64ad453d820d14e607849ae857f001229e41db8a7c81d3001c06e80a116ca024400380dd0142023c53893c916ae2d8c39d812717fa0a0c93280e9028e161c4868b6102962d74a1f836516b2095c2578139020a519a0a5c00701ba02840478a7116ae09049e48b630e76049c93281470d1e50a40c3838d04ae041609983cb039a0f741e78b6716aa2d6c34487050b2208541de81048273001c06e80a116c2001c06e80a1024e53bc5b38b6324ca024409c933f287e2d64257946707960f3c5aa82ab01222a8c3ce4139800e2d8c1078195095e15f45518b5924f62d7a093c53b121a2d8208dc73f0e762e02081c0dd29aa0bec11180170f8e040a03ac0750049040e12785a303f903be1eb84a70cd219ac0774101820251b204dc511013504063fd876706f103fe62982d90a4d027e37a809f2955035609e805c80ef1b940e94069874a01a41a78357001501a604883570031012e37786fb002e1bd406e83330c7217ec08d804b051a0d8a025c33529a900ee01d8eed0096113c862404b882a00ec7768007052e10aa01dc04b009a4314003803b00de01a4870819d03760a34995905f1852052c03b8b51169a158c5a74069809a43142ff804b051a417c33e9482809701340c2403b809600ec870404b800e012c8068f5100d211dc86a928f21a60c7424981bb096501a60c2804b800e3d4486a80ff00764384146928f141a020ca1e403ba1aa4a3c06a401580b20a341498015009600ec761900300d21114802874b00aa1c32034c28d0096005480182931d86016480682bd0e95012e00a8101003a0a24149828d0096001c21e875500d2040c22280e9154642fc3a584ad088e003c0934103803a0a341498289002a040c03484450a9a0802093c601219101a61468293002a01640898069080d040e20780070eaa430421e8103140d0056080801509de03ce2078a24802b0404220801d05124cbc1498015089606ac011826306de10842078007024e120c0798231017e341a079c84f01e5049e3748a0682030a4c146804d02021d2c00380db020610f206dc00701b63b9c80190bf0366111a08fc64f041101a6215805900d2062c083c7551dcd040600e828d05260a2402684450356001c2158101121a0d9c3258a2482032e746538b88818301043ba40678df202fa025c28d0526019c14881590432001c0258441018210840b78b8881833bb480690cf21aa0154397404b800e0a4c0338291009601640ac8899030a147421e810303162782033c2910452086422284510202019c225828d1132037425580070a3a12cc2a692832955019e146815908a2019c10c822104ea041c1c083f10272150c2a3943f2376030413241078522012c1b3410188a20a34083810100960a44114821906ce07941c08127066e17c49ef82f28203001c083844502022264148821908960bcc145854d250602fa083c229039103ee07d900320163fdc18f841c81f745443aa879721461efc861404b823e05641488263051a0a4c003819901f6012c2208899020e0bcc37480dd0c5a06ec50689e1141e282c3e9853b08062812083c2931132019c114821902e103ee14980670452086408380fb039322641d541078332001c149828d02b20a441148219020e0bcc37481bb13c2283c505853b08550666003829302b2019c1488229043209d4299810f02e21ba44f08a0d141e1cec44b848b13fd05c607d83aa82df06ec2eb848305e505660ff819905220a341108219052605bc1898171011e08a406e82f90392001c17082f303761ba45068a091416283c29a815883ff) (ReplayFast.packedGroup 6 0x1b423f801f06ea027c02d834506ba1bdc1ad863b051e52aca2e80770a961114228854d07e6029c00384b300c602dc28e87b5022a00bc0be8663039a494c1b6879080f312c408f8a530ad21ccc11c89bb25b632cc1878a4e80ef001c00a835d003e027c37b94ab0a1206ec31d8e230796016c316807701160a4c10e407780265174229807714fe2a144f08247061212d453791fd05ca089c53e407781fe12cc92294d480db007c04f801506ea055c68d8702803f00541ba801f027d016e02d804e80d7001c32f4063a1524aa47fd4005800a4ba202dc44b027e12141f1404f802a07a2022c0070ca6004a01ac0070025005600a803506a200540488018806b00540488019006a04fc0ed8015067e057c01a8357052a005c04881bf2956027c0fa8b531546018a00fc6851149005600a801f0dee00d634280171149007e00a8045066604d40b7801f102a024409a83e707d6037438b8147011e50cc0278359006a0e6c2aa404f85360a2400e8789015d011600f801501ba023c03b830b028e011414682890082013c3c4836a808b4a3c00a80dd061601dc00f8333102a02440ed808f08fe013c0268163008a010409d80350f1209cc21d40458122023c2228555011e010444c813b0a6209cc12c8a930429007e00a8091003e1c5ca1d863905fe1e1200fc01f002a0ccc047804507d60acc0b7867104c2099c0b08366808b005c3c7401f802a037437b8077002e19c200ac091003e005494780cf081a076c551822e803f47bc048928f019a033c00a8487051e103431d805b088a0fb4035871724b201b4022854304460fa400f869a80db023c2aa9509000e14a40b8406ba3de051c02d83690e9215342b6405b81224a3c03c81bb23de52140a380cf002a06fc0b181db0e920da40c38aa305ae04ea022d485081a02440ed810916a610841f684090e922ab410183690686150c7a28523047d0056947828f0122023c24380cf090a0334063801500da0dac1b193d705a60114073806b088a150c00f874900b501ae048845300d604ea036c015090a033c243840d0122076c146819d15460464125856d037e10340488aa305860a3c0ed80450e920da40368445025a028a036c09d08a500560638485090e0244a55804500da0a341af834911320e143a483690292150c00a802280db121ca558045090a033c20681bf0122076c551811900c70b0c125812d1049015e09a8333053d00d60478019000e14a40ca40238a8605d4210821e802701b45d58013073e008c5cb8bb117022a041cb803500ae146c0bd94d504aa03940a7810c806b01b45d58b9700c609cc04494d5006a0cbc5cf403580260e7c0368bab17622e040118a81072e00d45cb40899762004c1cf8b8100462a041cb82410236146c1408b9f0f4a0a6a031cbb100da2eac009839f1702008c5408397172e24b42b78057973e00d629c854d0075008e1cf80dd011e122ca6a80ed04660a0404481730fc1004e0368bab004600d400986bd172e1a2419d401380da2eac01185a517020aec009403597020f2c009c02300262d8c0368bab074a2ec4540889b0a722e5c0fb8b9e8047004c5b1806d17562e041d28bb1150200d401183cb113614cca4f402380ae01b45d58035049e004c1d28a8117622e040118b6300c606cc1b982750205018e9008005026d015e0368bab006a004c011824f01220064040835106ae050a01acb6300260e94540816517622e04011838f07ea01b45d5825707a6226c5cb8539173e011401a8a0c804701b45d580230b3e2e5a011c013074a2a045d9838f16c60fd40368bab04ae2e041e980230e72529c50687e500122d3c5d8869106e62e5c173858900c61ac45d2402384ae2d8c00983a5150205941c783f500da2eac5c083d31762226c29c8b97006a2e7a009cb631702004c1c98bb0802702940c094d51502015c12b8b9700da2eac5c080dd125a0ab40b3801300462ecc3e294a7053a0aa43f28ba916e102965b1816500da2eac5c0839100ae095c1fa80d7141a2e5c2a6803b006a2e7c29c8bb0806b08ec0fb8035037a2ecc5d28b8d294e06d406c80a481af01b45d58b53172d015e958806d175653545c08b6329362a041c8824100822ecc39c824f01ba2ec45cb859f02ba04dc5b881b308020dcc3f282750fae0ee46ef829d00ae47fc94586270aea2e92036cbb101ae2e0403694d5072e060206bcbb100122e04036839707262a045b180930bc6122a036c5c301ae056c12b857d174a06940048129004a2e5c2bc811d00da00ec0d981d70a864db4367835300b104765d885c30a66047423541a581ae056c12b8581176615f45d28b97125a5354210809119462a8c48e85fa82b72e5c0208bb30af62e944889331125a17ea094d275096504762bc803b0382065c29a8151173e2e5c12b81d92319035e06b8b970b86517423540d78b8624b491b91b5109a0f2c0d9878310f6072408e8b632a120c8c1c38b9f02b60a04a6a8181035a035c099836104e60714a73812907a504762e191b5246e21343c1887b039200ec0d983a70f9620ac0d28a8103022834182811d173e15145cb411da5f2223408e8210834b06945d841c9804a0e941cf94d515022d8c18a806f003219e41038bb083670aec5b8804107a22eca0d2d237109a21ec3a294ca82a741043aa911c82930a3c02dc69b06d1)))) (q (q (ReplayFast.packedGroup 6 0xa44860800700260a4ca8b804f28c9001600380010522430414080050a5100b6137833d0c02447c00e911c800b05fc00082931e0a00148878055051a409c01880071a8209a2002c00100120a44860800528ba037a012c2a9028a079402081aa800b00041498f0505224304070818f088a4462000c0dd000e41b4016902700ca019c17092fd05ee0bec10d822901e202b40308023004e0a6401281af1e0a170c1028053006200141098fbd0c1a443c222843f22321444000406185c201941ba902720da430414d8449221e32fc3d487a30f861e5c0c28fbd0086018440b90a90642445a033c02d29aa0196048813b004e0a6a016c295052e0194033802d045a447431d804b0106018a032d0c120da0374003909305ee0b8ca6a808f14de013c1ac8db121d500b614b8f05051a18b40338f6300ca43ac01683591f79019e14b828d052a02a403382af2182001ca6a808f113205642944067a18203745fe81830372013c0704065891a21bc8ff80b501ba0f2c97e82fb1b9e03c44d683290efd00b609980fd000e02e4037810b005a41b403290c1009e01cc4f0876101ba096c3b682fb16ea21bc889406581fa001c8368053052a409c3008f968003062c0004063a6560ae2030c12305a6068417a405b802653fc4f18061096a0c24537922b1685012600984af01960fdc3114027874a001c14c804900c6016c020829100ca1ca4a6a83b9004e049c27f83fc80cb0a4406e82990092010403294d505f6069c10d80f125fa1774013944d0e2e1d1c3f7852c80cb547c33a93650d2a095422988990e2e1fbc04083ba8093018c0118041052a001c009829100920a6408280f700ca194c7889125209606dc83b40658082018c14a80070c1201261a8829100b6008c0318041052a001c12b8441089e0cfc1ab806700ca012444c8aa3021619a427781c708f2120c965925b0a5e1362033d0fd1f8e18d40eb84832275012600b806511322a8c085915f026201241804065800e005c259940308462dbc07784750189018e1a88017052a0cfc1ab806505220a641cf815f00ce1a2403186c5078a085c11192f70e9207b40bc81c5086a0412033c065067e0d4414c82910082019c445845f2a92038a033c0170bf619a433287b1042e0884111852d109e1774087871905f60dc2032c29101c20d5c19f829506a2016c020829900ce018c032939904fe12dc038818b1dc23bf400383ad1192110477b406386a2005c031406781c2016c03384210d12092c14c8357052a0d443f6807103164aa476240678082117caa4842480cb0d4400b870280c71a1c2fd405b8082527c1ab835100b61f34939810480b70104a4f80cf0209010602d844500824cbca6a40518ca64042020c0510082007422584890b42174406e838a80830144020805b077e0074031844b00a2151c2a6855300ce02ac23e804100b6117c23980650755019e248848d0b42162c2e885d30d16117c2398075010e157c21640518082016c092805b0c160414020844b0e9611441c782ef29aa0eac14085e30f21010602d94d500d21144225801d00da123402084f506a2019a020c069003a112c036848d00b6010427a80770d16117c9ef87b10446014203bc01d089601b4246805b00d216b4054952d0b42010422881050535010600e844b00da123403484f508a2016c1ba8291051a50ac14080bf00821bb437c826d027a0aac97587751ba101b603484452442373c0f7866b0b2a01b4a158749027901b61ce835106b60bba034c0630896111400e82f109210196111821b04f615ca031c66909ca152c02d837500c6112c06084df194617ea031c4e50a9619a400e805b06ea018ca4c851f0896123424886ed066217ea031c01d0b2a112c248405ba51e031c225801d01222a8c02d854d255a19d4486854b0d16117c04386670ba215cc9fb405b81222a8c0319433018e03340678445011e016c03684fd0f12019404b806919e616ec004828880db02442228063003a112c02d828d154650cc06380cd019e023c050806909ea1a1c2a18489027217ec910846727ea102c3a4822f017a1cac0cc40698a96155422f82a480b72a8c44c80c705de457c1af834900b61dfa031c35101220d5c14a8435002e0cfc2228291251e226455180c722be00ac02dc131095a1394196856c809f3c140c48fbc805f007477880451dd5008e00a8105002a013c11884811c46121403481bb089a008c12780b303f5008e02782310345007602d801506ea027c00f806d08fe00bc232863b051e47bca55806300ee057499680c904564cc428487ad004634dc2708361003a0a5ca2640238046148c15b4077802a01b42328063037652aca2e828f0c7611fc05c801f03220dd404f862d0cf21dd403c84f101124ecc22e8077002a027c0c8801f00da119431d94ab00c6022403c84f10376016c003817d21ae446c89d80b71f920d243e090ac8113369c1ba814b07f2089c98e944c80f30054036846500c606eca55945d1c4618ec017847f0172007c1ba809f0c5a19e41f9850906be4ba41a5846f00ee001c1d4407780ee12ca031c445002a0dd431d828f2956029c2a6860b00c501de258816d00f1018e00a8375013e01b423f854b07e652ac2a68e23005e007c03180770692001c0be82b080ef04b405b4063a95613f4017806d045606a4462402f802a) (ReplayFast.packedGroup 6 0x10c0a880bb0162048400c803d0395008e2f38028801f00a406e82fb051a014401480dd05f60a4c0d5816b0066002c04982f3288e01aa005c1bb000b013400780f3004603740258639000a00a4018850708220172002c00f0c72008c003801301ba013c0798551088a0bbc13a80d500161bc4373802d00b6001499783110056019a007c0f328ba0a3c0118007002e00a402b80e1001e00ac9158055050e4b7a007c28f01ea003a033c00700ae03845c194d900a90176011800b00ba065a00ec01d0126002c1a680288043019c00e8293052e001c0138041089e0004045874b0eaa18240a98f7f0bfe008406e8029022616f2033c449089e00040338023035e0a54a16841d0fe21d340038755205e01a41498511235a3f72034c44f0002019c2288023035e0a54a16841d0fee21943f8874d1efe40f481782931fba22f48d6903b00d21b8c26e4069a0860ed47fd83d90cfd019e228844f00024aa4227800100ce0a5ca1690431efe40f40c68d910d46044c08b91c50a7e40ec32b809a80cf0a5c227874a800b0014075400d800a0032012c20b0049016e002805a80cb0014082405f8416055202ec00500b9015e00280da80ab00140744053800a4ef2028c005075500f610581c4806f00140dc4033800a122a005c005001500c61058682805b082c2f5402b800a12ca014c00529a9007e10588168033082c0e14017800a32d200ac005140500264fe800580320244a19808f00121e4400f804d000a4a3c06380cd002e1a6400a80370122023c03280c3050a00aca26804108ae155200bc09127de0bfc1c483250e11005600a81cf0011005600a8017003f024417f947d0062157200ac009000a001c01e4009809a005400f8029051a00e4002800903be007c00380130ca60604016806d0c0614ec8728041007500a60038013003e00a43aa8050805300e400f40058122042c002828d000a011c0148015006e098412a801f0122023c0198453008215342a38899021e001c370812b022605cc12885290072016402981b1011a230a029c0910092014c85e4033800a00a4222803280a70ddc82d4033808e00dc130825501221a54a8f93650e2e2264551810f0cea0204370812b289a14b409780f880534a3c2258722800b0ec4002809104aa46ec449928f04c6226433a8445029e48ec0c380cd00510016029809100824a3c026854d002a0b4412a8007000a0db444c814f0762017c33a8aa3017246ec13a8263011e4ab406680cf0c8e067c9eb825702662a4c16987170e3e0f2c2049259053a15e40f187870f6e00cc0ea82ed02ed00ce00f8091007203ec019843c80a74d9438c95390e2e1a5412a928f0762024444c805f0a5e120ca26403f807e1b4c0394049806a3bec3298f0300923b14027c0150485012602692a91de900f600f808f00920c6a01bc037052a0d040488899051a0e140e74037852a005400f835b051a013401c8037008a439201cc045219100de00f8603000e004c329802d812203dc778948320c1007e00c80370302013400f8007005a063c304802d002a001c01b804d000203dc0208445035e1d549e68055205d00de00a8181009a000400f80f7051a00b40c78069279a30540d78041227900c6231861a803f0244085801f012200c400a90d90bfa00dc86d835f01fe060201bc5fd0082436a018c01f01223bac018812b030203fc222844b00cd00c600f80911dd600d407b828d021e4174004825500a606040ef806d0a7600ec9e6804e803f402401886070c02181400090d9003e436a018c0911dd6402401880f7000e3e5c8a880550f3e43343fc84410f660002016c037082a00b201bc0370122023c00380190a523baa00cc091003100de048800100ea000403b8ec91df60e7c01b801705fe09cc2ae803904960e1c19186c5050a0f3201cc01703ea097ca134037800e005c17f86c90aba183c31c8f0d1bba00e401e80371d76031c1af805700e101de954800080eb4aa4764829506b60d641a08eeb1e1e3aec1748ee2801b003404a919701a501ce06891de806f00b40398f2f0c0e001c20a8037254501ce14a828d00e63c6c79e80751ede01dc01680411ed200f402981d10ece1fec20e85ff003a3db203acf3d00ea01de14b8eaa80eb00b47a780731e3604047b48831088a3d9a039cf4f005a01d475580771ed201047b784451ece0a3479e819300e501de03b835f1edd01de03a8eab005a180ca3686a30fee21949cb807280eb00b41af84511ede0d1c7b48f470d4605041498f3c80e70d1c7a3407184e6067a036c00728b501a60298c2f088a41ca033c00101ee51248664019804e0062031c41b10fa3a9a030c74302362e0a027c44b000100b60268000800b2a8c8dd831280030014a6a8001051a409c030911d0c020a4486082931e0a00b43cd885f000e013c84983170d921e5c3d7928f019e095c031847d222637548f581dd21d5018e047911b0da6160488f804122321a540c78a7e80c3001400a94d4809f00140008291009e388c0258062809f00144378489009e023ca6a404f800a21bc24693a5074e02a4000828d204e0a4c782911d0522430401687970222013c030804303e64ee488b8067031e446402084f7223e323c65790a880cf03dc0038bf280c303dc000828d204e0a4486082931e0a00b43cf876500f63ef2027c0050002)) (q (ReplayFast.packedGroup 4 0xa0444b80548033001c00785288027004c0018001003a00e2009c44f0007000c0268ee68007000c7788005001600362a680f28007004c001800d082a006c009c003006e3b0c009804905b610540834013800600dc76180131dde014c76a803f0049004e0018019002600361ac800d0091004e0098019800600dc23e8ee9004e3baa009c415003500362ff80630fea217c75380191de60b7c3fb886507dd000e20a8025005a01647738cdf002601240068ea700460a7400183411dbd004e02c8ee700263a9c006c02d1dce1b0c02c802f1da20064779841f000e1fc43fd87f70fea1df4432885f001a0fbc024400d80323bcc02385ff080a00d41a08edf001a197413b862f07a900be146802d800e10f2013c7530b81008e011802580323bca011ced5004a0164011801a804b3a9c76a80990c2a0b2c773841f0eb631ac3f887af06125022011c34706b23b7c1538048803718b41d0843c8033009c0174015801e0382008c01b0021000e2fe800280270b7c166400f874a001c00980dd0052008c028803305f6003c14e805504ea0a4c14682830a66010400c921f004a47fc1b38319033609142bb836b002e0f2c34882eb002a2da45be928b0fb61f743e5885106fa01f40b48b7f0a922dea012c02300a200a406e82fb05060a3414980248033) (q (ReplayFast.packedGroup 3 0x6bc000801b219900c6003852900520084019801102e6008c3bf82ee8013017c004401180220022014c2e1005100be2de8008805b4ffc0044027a65e0022012d2e10011008e0768008803f007c02c402180520a0400c401d81ba007200fc03b0316000a004c035003e0c440038008803f001c5a340038026000a00ec2fb0051004e037801325520a5c00e8451001640440228020803b01bc00992a9052e40240378013003a17fc20b87f510be1fc43a6808508a200ec14b80070ca60b1c6e590071fc602d42248293003e1c4a00ec45100de004c14b800b2552404200dc07f20b9005e13a80070052005401a801700c2) (ReplayFast.packedGroup 2 0xf00020194148801d04364bdc07940018002005401480dd0006004c005801f01e6010c0a68009005e00b414682f2800703740148019004200cc0b98025002208a401183850efe15c40614001809a001c2998041006200a4222800d0006005c01380050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34770 : (runProg 6 (evenMask 217) (s34770,get4 s34770 0) p34770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h86 h88 h90 h96 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7227,(R u1 Z3 1)⟩,⟨Z722,(R Z4787 u86 86),Z722,Z722⟩,⟨Z1629,(R (R Z5636 u42 42) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R Z6424 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3864,Z7429,(R u100 Z174 100)⟩,⟨(R u84 Z948 84),(R (R Z4949 u86 86) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1967 102),(R Z5833 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6635 u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z369 24),Z4176,(R Z7716 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1185 24),(R Z5124 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨Z3226,Z6835,Z3226,Z3226⟩⟩,⟨⟨Z567,(R Z4536 u96 96),Z567,Z567⟩,⟨Z1381,(R (R (R Z5370 u86 86) u96 96) u120 120),Z1381,Z1381⟩,⟨Z2364,Z6192,Z2364,Z2364⟩,⟨Z3433,Z7048,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,Z7244,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4838 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z5662 u96 96),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2738 113),Z6476,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3976,Z7567,(R u1 Z211 1)⟩,⟨Z1037,(R Z4989 u124 124),Z1037,Z1037⟩,⟨Z2002,Z5853,Z2002,Z2002⟩,⟨Z3084,Z6710,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4286 u42 42) u86 86),Z7754,(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z5165 u42 42),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,Z6056,Z2223,Z2223⟩,⟨(R u127 Z3254 127),Z6901,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z607,(R Z4638 u120 120),Z607,Z607⟩,⟨(R u90 Z1423 90),(R (R Z5406 u86 86) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u102 Z2388 102),Z6220,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3496,Z7109,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R Z7276 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R Z4884 u42 42),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5735 u42 42) u96 96) u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u63 Z2815 63),Z6526,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4044 u124 124),(R Z7645 u104 104),(R Z272 u38 38)⟩,⟨Z1081,(R Z5038 u42 42),Z1081,Z1081⟩,⟨(R Z2105 u42 42),Z5906,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),Z6749,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4340,(R Z7832 u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1319 90),(R (R Z5190 u120 120) u124 124),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2269,Z6106,Z2269,Z2269⟩,⟨(R u63 Z3272 63),Z6935,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4684 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5456 u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3557,Z7144,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,Z7341,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4913,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),(R (R Z5752 u96 96) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4112 u120 120),Z7680,(R u15 Z318 15)⟩,⟨Z1129,(R Z5073 u86 86),Z1129,Z1129⟩,⟨Z2135,Z5982,Z2135,Z2135⟩,⟨Z3201,Z6807,Z3201,Z3201⟩⟩,⟨⟨Z507,(R Z4464 u124 124),Z507,Z507⟩,⟨(R u90 Z1335 90),(R Z5348 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2318,Z6150,Z2318,Z2318⟩,⟨Z3353,Z6990,Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4735 u86 86),Z695,Z695⟩,⟨(R Z1522 u26 26),(R Z5503 u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2510 49),Z6312,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3602,Z7186,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R Z7231 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z729 15),(R Z4793 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z6450,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3874,Z7436,(R u84 Z181 84)⟩,⟨(R Z969 u115 115),(R Z4955 u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5837 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u90 Z3010 90),(R Z6647 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4254 u86 86),Z7725,(R Z401 u104 104)⟩,⟨(R u24 Z1192 24),Z5130,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2184,Z6022,Z2184,Z2184⟩,⟨(R u63 Z3235 63),(R Z6864 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R (R Z4544 u96 96) u120 120),Z579,Z579⟩,⟨Z1390,(R Z5391 u86 86),Z1390,Z1390⟩,⟨Z2375,Z6199,Z2375,Z2375⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7252,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4854 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6490,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R Z7590 u104 104),(R u65 Z226 65)⟩,⟨Z1063,(R (R Z5005 u42 42) u96 96),Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z5857 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3094,Z6720,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4298 u86 86),Z7768,(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),(R Z5169 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2236,Z6068,Z2236,Z2236⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z614,(R Z4654 u42 42),Z614,Z614⟩,⟨Z1452,(R Z5411 u86 86),Z1452,Z1452⟩,⟨(R u102 Z2392 102),Z6232,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3503,Z7113,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,Z7283,(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R Z4888 u42 42),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5739 u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u63 Z2826 63),(R Z6542 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4060 u86 86),Z7650,(R u102 Z282 102)⟩,⟨Z1085,Z5043,Z1085,Z1085⟩,⟨Z2112,Z5954,Z2112,Z2112⟩,⟨Z3177,(R Z6757 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z491 90),(R Z4358 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1323 90),(R (R Z5320 u42 42) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2275,Z6122,Z2275,Z2275⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6971,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R Z5460 u96 96),Z1499,Z1499⟩,⟨Z2475,Z6272,Z2475,Z2475⟩,⟨Z3572,(R Z7154 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7351,(R u65 Z129 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4918 u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1906 102),(R (R Z5820 u42 42) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2946 113),Z6580,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4128 u86 86),Z7689,(R u79 Z334 79)⟩,⟨Z1141,(R Z5080 u86 86),Z1141,Z1141⟩,⟨Z2167,Z5987,Z2167,Z2167⟩,⟨Z3213,Z6821,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u42 42),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1339 90),(R (R Z5352 u86 86) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨Z3372,(R Z7017 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z704,Z4743,Z704,Z704⟩,⟨Z1536,(R Z5587 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6330,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3616,Z7193,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7236,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4802 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5648 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6460,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3881,Z7442,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4963 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5843 u42 42),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4263 u86 86),Z7736,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),(R Z5136 u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R u63 Z3242 63),Z6876,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z586,(R Z4551 u96 96),Z586,Z586⟩,⟨Z1400,(R (R Z5397 u42 42) u86 86),Z1400,Z1400⟩,⟨Z2380,(R Z6206 u104 104),Z2380,Z2380⟩,⟨Z3462,Z7070,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,Z7260,(R u1 Z38 1)⟩,⟨(R u79 Z755 79),(R Z4858 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R Z5725 u42 42) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,Z6499,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z4017,Z7633,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R (R Z5009 u96 96) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2039,(R Z5862 u124 124),Z2039,Z2039⟩,⟨(R u63 Z3127 63),Z6729,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R (R Z4305 u86 86) u124 124),(R Z7798 u104 104),Z455⟩,⟨Z1274,(R (R Z5175 u42 42) u120 120),Z1274,Z1274⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z3264,Z6911,Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R Z4664 u42 42) u120 120),Z618,Z618⟩,⟨Z1470,(R (R (R Z5415 u86 86) u120 120) u124 124),Z1470,Z1470⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3519,Z7118,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,Z7292,(R u1 Z89 1)⟩,⟨(R u79 Z789 79),(R Z4898 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5743 u96 96),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R Z2855 u115 115) u120 120),Z6548,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4080 u96 96),Z7658,(R u102 Z291 102)⟩,⟨(R u24 Z1089 24),Z5047,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2119,Z5962,Z2119,Z2119⟩,⟨Z3188,Z6767,Z3188,Z3188⟩⟩,⟨⟨(R u90 Z497 90),(R Z4426 u96 96),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1327 90),(R (R Z5325 u86 86) u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u100 Z2283 100),Z6130,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3320,Z6977,Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4710 u120 120),Z683,Z683⟩,⟨Z1504,(R Z5490 u42 42),Z1504,Z1504⟩,⟨Z2492,Z6280,Z2492,Z2492⟩,⟨Z3581,Z7165,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z146,Z3848,(R Z7363 u104 104),Z146⟩,⟨(R Z889 u26 26),(R Z4939 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1917,Z5824,Z1917,Z1917⟩,⟨(R u113 Z2955 113),Z6600,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4144,Z7695,(R u79 Z343 79)⟩,⟨Z1168,(R (R Z5085 u86 86) u120 120),Z1168,Z1168⟩,⟨Z2172,Z5996,Z2172,Z2172⟩,⟨Z3218,Z6827,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z545 79),(R Z4508 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1345,(R (R Z5360 u86 86) u120 120),Z1345,Z1345⟩,⟨Z2343,Z6174,Z2343,Z2343⟩,⟨Z3380,Z7022,Z3380,Z3380⟩⟩,⟨⟨Z714,(R Z4752 u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5601 u42 42) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6346,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3632,Z7197,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z7240,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4811 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5656 u42 42) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2727 113),(R Z6468 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7472 u104 104),(R u1 Z200 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4985,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1984,(R (R Z5848 u42 42) u124 124),Z1984,Z1984⟩,⟨(R u127 Z3063 127),Z6686,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4271 u86 86) u96 96),(R Z7749 u104 104),(R u1 Z421 1)⟩,⟨Z1235,(R Z5144 u96 96),Z1235,Z1235⟩,⟨Z2212,Z6040,Z2212,Z2212⟩,⟨(R u127 Z3250 127),Z6891,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z595,Z4626,Z595,Z595⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5401 u42 42) u86 86) u124 124),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2384,Z6212,Z2384,Z2384⟩,⟨Z3489,Z7081,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7270,(R u1 Z42 1)⟩,⟨(R u15 Z760 15),Z4879,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),(R (R Z5729 u96 96) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2787 102),(R Z6507 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z247,Z4034,Z7638,Z247⟩,⟨(R u24 Z1077 24),Z5032,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5869 u120 120) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3152 127),Z6737,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4312 u86 86),(R Z7819 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1315 90),(R Z5181 u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2252,Z6098,Z2252,Z2252⟩,⟨(R u63 Z3268 63),Z6916,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4676,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R Z5436 u42 42),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6254,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3547,Z7123,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7321,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4902 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5748 u96 96) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),Z6556,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4100,(R Z7671 u104 104),(R u15 Z309 15)⟩,⟨Z1093,(R Z5051 u120 120),Z1093,Z1093⟩,⟨Z2130,Z5970,Z2130,Z2130⟩,⟨Z3197,Z6783,Z3197,Z3197⟩⟩,⟨⟨(R u90 Z502 90),Z4446,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1331 90),(R Z5344 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2302,(R Z6142 u104 104),Z2302,Z2302⟩,⟨Z3327,Z6984,Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R Z4724 u120 120) u124 124),Z691,Z691⟩,⟨Z1514,Z5495,Z1514,Z1514⟩,⟨Z2503,Z6302,Z2503,Z2503⟩,⟨Z3591,Z7176,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3859,Z7391,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R (R Z4945 u42 42) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1957 102),Z5828,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z356 24),(R Z4164 u42 42),Z7708,(R u24 Z356 24)⟩,⟨(R Z1179 u88 88),(R Z5091 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2176,(R Z6003 u104 104),Z2176,Z2176⟩,⟨Z3222,Z6831,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4527 u42 42) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1364,(R (R (R Z5366 u42 42) u86 86) u96 96),Z1364,Z1364⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨Z3417,Z7038,Z3417,Z3417⟩⟩,⟨⟨Z718,Z4764,Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5605 u96 96) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6410,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3639,Z7216,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7228,(R u1 Z4 1)⟩,⟨Z723,(R (R Z4788 u86 86) u96 96),Z723,Z723⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6428,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3866,Z7432,(R u84 Z175 84)⟩,⟨(R u84 Z949 84),(R (R Z4950 u86 86) u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1968 102),Z5834,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2997,(R Z6636 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u24 Z372 24),(R Z4180 u120 120),Z7718,(R u24 Z372 24)⟩,⟨(R u24 Z1186 24),(R Z5125 u124 124),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2181,Z6012,Z2181,Z2181⟩,⟨Z3227,Z6837,Z3227,Z3227⟩⟩,⟨⟨Z569,(R Z4538 u96 96),Z569,Z569⟩,⟨Z1382,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),Z6194,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3434,Z7051,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z7246,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4851 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5683,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2739 113),Z6478,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,Z7568,(R u1 Z213 1)⟩,⟨Z1045,(R Z4991 u96 96),Z1045,Z1045⟩,⟨Z2016,(R Z5854 u120 120),Z2016,Z2016⟩,⟨Z3087,Z6713,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4288 u42 42) u86 86),Z7759,(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),Z5166,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨(R u127 Z3255 127),Z6902,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z611,(R Z4644 u124 124),Z611,Z611⟩,⟨(R u84 Z1428 84),(R Z5408 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u102 Z2389 102),Z6226,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3498,Z7110,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R Z7277 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R Z4885 u42 42),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1848 100),(R (R (R Z5736 u42 42) u96 96) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2820 63),Z6530,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4048,Z7646,(R Z273 u38 38)⟩,⟨Z1082,(R (R Z5039 u42 42) u120 120),Z1082,Z1082⟩,⟨(R Z2107 u42 42),Z5914,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),Z6752,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,(R Z4344 u42 42),Z7836,Z486⟩,⟨(R u90 Z1320 90),(R Z5314 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u100 Z2270 100),Z6108,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u63 Z3273 63),Z6941,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4688 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z5457 u42 42) u96 96),Z1495,Z1495⟩,⟨Z2454,(R Z6267 u104 104),Z2454,Z2454⟩,⟨Z3559,Z7147,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,Z7343,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4915,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5817 u42 42),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),Z6571,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4116 u124 124),Z7681,(R u15 Z320 15)⟩,⟨(R u24 Z1130 24),(R Z5075 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2163,Z5983,Z2163,Z2163⟩,⟨Z3203,(R Z6811 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨(R u90 Z1336 90),(R (R Z5349 u86 86) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2319,Z6152,Z2319,Z2319⟩,⟨Z3355,(R Z6994 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z696,Z4736,Z696,Z696⟩,⟨(R Z1525 u26 26),(R Z5504 u124 124),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2511 49),Z6315,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3613,Z7190,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7232,(R u1 Z9 1)⟩,⟨(R u15 Z730 15),(R Z4795 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5645 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z6452,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3875,(R Z7437 u104 104),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z998 84),(R Z4959 u42 42),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5838 u42 42),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z3012 u114 114) u124 124),(R Z6648 u104 104),(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4256 u86 86),Z7728,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1196 24),(R Z5131 u42 42),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2186,Z6024,Z2186,Z2186⟩,⟨(R u63 Z3237 63),(R Z6865 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z580,(R (R Z4546 u96 96) u124 124),Z580,Z580⟩,⟨Z1392,(R Z5393 u86 86),Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6200,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7255,(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R Z4855 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z5694,Z1783,Z1783⟩,⟨Z2750,Z6492,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4002,Z7592,(R u65 Z227 65)⟩,⟨Z1064,(R Z5006 u96 96),Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z5858 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3096 u52 52),(R Z6724 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4300 u86 86),(R Z7781 u104 104),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),(R Z5170 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2237,(R Z6075 u104 104),Z2237,Z2237⟩,⟨(R u127 Z3260 127),Z6908,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z615,(R Z4656 u42 42),Z615,Z615⟩,⟨Z1454,(R (R Z5412 u86 86) u120 120),Z1454,Z1454⟩,⟨Z2393,Z6234,Z2393,Z2393⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7285,(R u65 Z70 65)⟩,⟨(R u79 Z785 79),Z4889,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5740 u96 96) u120 120),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u127 Z2846 127),(R Z6543 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z4072,Z7651,Z284⟩,⟨Z1086,(R Z5044 u120 120),Z1086,Z1086⟩,⟨Z2113,Z5956,Z2113,Z2113⟩,⟨Z3182,Z6759,Z3182,Z3182⟩⟩,⟨⟨Z492,(R Z4360 u120 120),Z492,Z492⟩,⟨(R u90 Z1324 90),(R Z5321 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2277 100),Z6124,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩,⟨⟨Z669,(R Z4698 u120 120),Z669,Z669⟩,⟨Z1500,(R (R Z5461 u96 96) u120 120),Z1500,Z1500⟩,⟨Z2477,Z6274,Z2477,Z2477⟩,⟨Z3575,(R Z7157 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,Z7352,(R u65 Z130 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4919 u124 124),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1911,(R (R Z5821 u42 42) u124 124),Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6584,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4132,(R Z7690 u104 104),(R u79 Z335 79)⟩,⟨Z1142,(R (R Z5081 u42 42) u86 86),Z1142,Z1142⟩,⟨Z2168,Z5988,Z2168,Z2168⟩,⟨Z3214,(R Z6822 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z539 79),(R Z4488 u42 42),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1340 90),(R Z5355 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨Z3373,(R Z7018 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z708,Z4747,Z708,Z708⟩,⟨(R u90 Z1545 90),(R Z5591 u42 42),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),Z6332,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3618,Z7194,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7237,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z4807,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5650 u120 120) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6464,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3882,(R Z7446 u104 104),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4964 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1977,(R (R Z5844 u42 42) u120 120),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z6670,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4264 u86 86),(R Z7741 u104 104),Z406⟩,⟨(R u24 (R Z1203 u20 20) 24),Z5137,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2191,Z6034,Z2191,Z2191⟩,⟨(R u63 Z3247 63),Z6884,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z587,(R Z4552 u96 96),Z587,Z587⟩,⟨Z1401,(R (R Z5398 u42 42) u86 86),Z1401,Z1401⟩,⟨Z2381,(R Z6207 u104 104),Z2381,Z2381⟩,⟨Z3465,Z7071,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7263,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4876 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5726 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2775,Z6500,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z4018,Z7635,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R (R Z5010 u96 96) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,(R Z5863 u120 120),Z2040,Z2040⟩,⟨(R u63 Z3128 63),Z6731,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R Z4306 u86 86) u124 124),(R Z7799 u104 104),Z459⟩,⟨Z1277,(R Z5177 u42 42),Z1277,Z1277⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨(R u63 Z3265 63),Z6912,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4668 u42 42) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5416 u86 86) u120 120),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7295,(R u1 Z91 1)⟩,⟨(R u79 Z791 79),(R Z4899 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5744 u96 96) u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u24 Z2875 24),Z6550,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4092,Z7662,(R Z294 u86 86)⟩,⟨(R u24 Z1090 24),(R Z5048 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2121,Z5964,Z2121,Z2121⟩,⟨Z3194,Z6768,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z499 90),(R Z4428 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1328 90),(R Z5326 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u100 Z2286 100),Z6132,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3324,Z6980,Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4712 u120 120),Z688,Z688⟩,⟨Z1508,(R (R Z5491 u42 42) u120 120),Z1508,Z1508⟩,⟨Z2493,Z6286,Z2493,Z2493⟩,⟨Z3582,Z7166,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3849,(R Z7378 u104 104),(R Z162 u20 20)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4940 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1923,(R Z5825 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z6603 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4146 u96 96),Z7701,(R u79 Z344 79)⟩,⟨Z1171,(R (R Z5086 u86 86) u124 124),Z1171,Z1171⟩,⟨Z2173,Z5998,Z2173,Z2173⟩,⟨Z3219,Z6828,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z550 79),Z4512,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1355,(R (R Z5361 u86 86) u124 124),Z1355,Z1355⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨Z3412,Z7027,Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4757 u96 96),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5602 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6402,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3633,Z7198,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7241 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R Z4827 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5659 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6470,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3946 u42 42),Z7474,(R u1 Z201 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4986,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1989,(R Z5849 u42 42),Z1989,Z1989⟩,⟨(R (R Z3068 u115 115) u124 124),Z6688,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4272 u86 86) u96 96),(R Z7750 u104 104),(R u1 Z424 1)⟩,⟨Z1248,(R (R Z5145 u96 96) u120 120),Z1248,Z1248⟩,⟨Z2214,Z6042,Z2214,Z2214⟩,⟨(R u127 Z3251 127),(R Z6894 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z604,Z4628,Z604,Z604⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5402 u42 42) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u102 Z2385 102),Z6214,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3491,Z7095,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z7272 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z761 15),(R Z4881 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),(R (R Z5730 u96 96) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z6508 u104 104),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩⟩,⟨⟨Z261,Z4036,Z7639,Z261⟩,⟨(R u24 Z1078 24),(R Z5033 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5870 u120 120),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3153 127),(R Z6741 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4320,(R Z7823 u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1316 90),Z5183,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2261,Z6100,Z2261,Z2261⟩,⟨(R u63 Z3269 63),Z6921,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4678,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5439,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6256,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3551,Z7126,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7332,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5749 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6562,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4104,(R Z7672 u104 104),(R u15 Z314 15)⟩,⟨Z1094,(R Z5052 u124 124),Z1094,Z1094⟩,⟨Z2131,Z5978,Z2131,Z2131⟩,⟨Z3198,Z6789,Z3198,Z3198⟩⟩,⟨⟨Z503,Z4456,Z503,Z503⟩,⟨(R u90 Z1332 90),(R (R Z5345 u42 42) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2303,(R Z6143 u104 104),Z2303,Z2303⟩,⟨Z3328,(R Z6985 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z692,(R Z4728 u120 120),Z692,Z692⟩,⟨Z1515,(R Z5496 u120 120),Z1515,Z1515⟩,⟨(R Z2504 u104 104),Z6304,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,Z7177,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3860,Z7412,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z939 u20 20),(R Z4946 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1958 102),(R Z5829 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2966,(R Z6631 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z360,Z4168,Z7710,Z360⟩,⟨(R Z1180 u88 88),(R Z5099 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2177,(R Z6004 u104 104),Z2177,Z2177⟩,⟨Z3223,(R Z6832 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4528 u42 42) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,(R (R Z5367 u86 86) u96 96),Z1366,Z1366⟩,⟨Z2351,Z6188,Z2351,Z2351⟩,⟨Z3418,Z7041,Z3418,Z3418⟩⟩,⟨⟨Z719,(R Z4765 u120 120),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6412,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3641,(R Z7220 u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7229,(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R Z4791 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6432,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3868,Z7434,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z951 84),(R Z4951 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1969 102),(R (R Z5835 u120 120) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z2998 90),(R Z6639 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z390,(R Z4184 u124 124),Z7721,Z390⟩,⟨(R u24 Z1190 24),Z5126,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2182,Z6015,Z2182,Z2182⟩,⟨Z3228,(R Z6841 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z576,(R Z4540 u96 96),Z576,Z576⟩,⟨Z1388,(R (R Z5372 u86 86) u96 96),Z1388,Z1388⟩,⟨(R Z2372 u38 38),Z6196,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3437,Z7052,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,Z7247,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R (R Z4852 u42 42) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),(R Z5689 u42 42),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),Z6486,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u86 86),Z7584,(R u65 Z221 65)⟩,⟨Z1046,Z4996,Z1046,Z1046⟩,⟨(R Z2024 u104 104),(R Z5855 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3092 u52 52),Z6714,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4292 u86 86),Z7761,(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),Z5167,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨(R u127 Z3256 127),Z6905,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,Z4648,Z612,Z612⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5409 u86 86) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2390,Z6228,Z2390,Z2390⟩,⟨Z3500,(R Z7111 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7278,(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z4886 u42 42) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5737 u42 42) u96 96),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u63 Z2823 63),Z6536,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z275,Z4052,Z7647,Z275⟩,⟨Z1083,(R (R Z5040 u42 42) u124 124),Z1083,Z1083⟩,⟨(R Z2108 u42 42),Z5915,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),Z6753,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4348,Z7848,(R u90 Z488 90)⟩,⟨(R u90 Z1321 90),(R Z5315 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2272,Z6110,Z2272,Z2272⟩,⟨(R u63 Z3274 63),Z6944,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5458 u96 96),Z1496,Z1496⟩,⟨Z2465,(R Z6268 u104 104),Z2465,Z2465⟩,⟨Z3560,Z7151,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7348,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5818 u42 42),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2940 113),(R Z6575 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4120,Z7687,(R u79 Z328 79)⟩,⟨(R u24 Z1135 24),(R Z5076 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2165,Z5984,Z2165,Z2165⟩,⟨Z3208,Z6818,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),(R Z4470 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1337 90),(R (R Z5350 u86 86) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2326,Z6156,Z2326,Z2326⟩,⟨Z3357,Z6996,Z3357,Z3357⟩⟩,⟨⟨Z697,Z4738,Z697,Z697⟩,⟨(R u90 Z1532 90),(R (R Z5506 u120 120) u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2512 49),(R Z6323 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3614,Z7191,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7233,(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z4796 u86 86) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5646,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6454,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3879,Z7439,(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4960,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5839 u42 42),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3018,(R Z6652 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4261 u86 86),Z7732,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1197 24),Z5134,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨(R u63 Z3239 63),(R Z6867 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z581,(R (R Z4548 u96 96) u124 124),Z581,Z581⟩,⟨Z1393,(R (R Z5394 u86 86) u120 120),Z1393,Z1393⟩,⟨Z2377,Z6202,Z2377,Z2377⟩,⟨Z3458,Z7063,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7256,(R u1 Z36 1)⟩,⟨(R u79 Z753 79),(R (R Z4856 u96 96) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1784,(R Z5696 u124 124),Z1784,Z1784⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),(R Z4006 u96 96),(R Z7614 u104 104),(R u65 Z232 65)⟩,⟨Z1069,(R Z5007 u96 96),Z1069,Z1069⟩,⟨Z2029,Z5859,Z2029,Z2029⟩,⟨Z3124,Z6726,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4302 u86 86) u120 120),Z7782,(R u65 Z450 65)⟩,⟨(R u90 Z1271 90),(R Z5172 u42 42),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2238,(R Z6076 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3261 127),Z6909,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z616,(R Z4658 u42 42),Z616,Z616⟩,⟨Z1464,(R (R Z5413 u86 86) u124 124),Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6242,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3506,Z7116,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7286,Z87⟩,⟨(R u79 Z786 79),(R Z4891 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1859 100),(R (R Z5741 u96 96) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2847 127),(R Z6544 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4076,(R Z7653 u104 104),(R u102 Z286 102)⟩,⟨(R u24 Z1087 24),(R Z5045 u124 124),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2115,Z5958,Z2115,Z2115⟩,⟨Z3183,Z6762,Z3183,Z3183⟩⟩,⟨⟨(R u90 Z495 90),(R Z4364 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1325 90),(R Z5323 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u100 Z2279 100),Z6126,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩,⟨⟨Z671,(R Z4704 u124 124),Z671,Z671⟩,⟨Z1502,(R (R Z5462 u96 96) u124 124),Z1502,Z1502⟩,⟨Z2478,Z6276,Z2478,Z2478⟩,⟨Z3578,Z7158,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R Z7355 u104 104),Z139⟩,⟨(R Z887 u20 20),Z4920,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1912,(R Z5822 u42 42),Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z6588,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,Z7692,(R u79 Z340 79)⟩,⟨Z1155,(R Z5083 u86 86),Z1155,Z1155⟩,⟨Z2169,Z5990,Z2169,Z2169⟩,⟨Z3215,Z6824,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z543 79),Z4500,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,(R (R Z5356 u42 42) u86 86),Z1341,Z1341⟩,⟨Z2339,Z6170,Z2339,Z2339⟩,⟨Z3375,(R Z7020 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z710,(R Z4748 u120 120),Z710,Z710⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5596 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),Z6336,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3619,(R Z7195 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7238,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4809,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z5651 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6466 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3883,Z7448,Z194⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4980 u96 96),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1978,(R Z5846 u42 42),Z1978,Z1978⟩,⟨(R u127 Z3056 127),Z6676,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4266 u86 86),Z7743,(R u1 Z414 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z5140 u96 96),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2203,Z6036,Z2203,Z2203⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z588,(R Z4622 u42 42),Z588,Z588⟩,⟨Z1404,(R (R Z5399 u42 42) u86 86),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R Z6208 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R Z7265 u104 104),(R u1 Z40 1)⟩,⟨Z758,Z4877,Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5727 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2776 u38 38),Z6502,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u42 42),(R Z7636 u104 104),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z5011 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R Z5864 u124 124),Z2050,Z2050⟩,⟨(R u63 Z3140 63),Z6733,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z460,(R (R Z4307 u86 86) u124 124),(R Z7802 u104 104),Z460⟩,⟨Z1280,Z5178,Z1280,Z1280⟩,⟨Z2248,Z6088,Z2248,Z2248⟩,⟨(R u63 Z3266 63),Z6913,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5417 u86 86) u124 124),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6250,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3524,Z7120,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z7296,(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4900,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R (R Z5745 u96 96) u124 124),Z1871,Z1871⟩,⟨(R Z2880 u52 52),Z6552,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z300,(R Z4096 u42 42),(R Z7668 u104 104),Z300⟩,⟨(R u24 Z1091 24),(R Z5049 u124 124),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨Z3195,Z6781,Z3195,Z3195⟩⟩,⟨⟨Z500,Z4440,Z500,Z500⟩,⟨(R u90 Z1329 90),(R Z5340 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2291 u124 124),Z6134,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,Z6982,Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4716 u124 124),Z689,Z689⟩,⟨Z1509,(R (R Z5492 u42 42) u124 124),Z1509,Z1509⟩,⟨(R Z2501 u104 104),Z6290,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3585,Z7172,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,Z7383,(R Z163 u36 36)⟩,⟨Z917,(R (R Z4941 u86 86) u96 96),Z917,Z917⟩,⟨(R u102 Z1955 102),(R Z5826 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2958 113),(R Z6604 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4148 u96 96),Z7703,(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R Z5087 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2174,Z6000,Z2174,Z2174⟩,⟨Z3220,Z6829,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),(R Z4524 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1356,(R Z5362 u86 86),Z1356,Z1356⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨Z3413,Z7029,Z3413,Z3413⟩⟩,⟨⟨Z716,Z4760,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6404,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3635,Z7200,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7242,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R Z4835 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5660 u96 96) u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),Z6472,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3958,Z7481,(R u1 Z206 1)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨Z1990,(R (R (R Z5850 u42 42) u120 120) u124 124),Z1990,Z1990⟩,⟨Z3074,Z6696,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z426 1),(R Z4282 u86 86),(R Z7752 u104 104),(R u1 Z426 1)⟩,⟨(R Z1256 u26 26),(R (R Z5146 u96 96) u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2217,Z6052,Z2217,Z2217⟩,⟨(R u127 Z3252 127),Z6896,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z605,Z4634,Z605,Z605⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5404 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2386,Z6216,Z2386,Z2386⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7273 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),Z4882,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),(R (R Z5733 u42 42) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,Z6510,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u38 38),(R Z4038 u120 120),Z7641,(R Z270 u38 38)⟩,⟨(R u24 Z1079 24),(R Z5034 u124 124),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨(R u127 Z3154 127),Z6746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4326 u96 96),(R Z7825 u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1317 90),(R Z5187 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6102,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3270 63),(R Z6925 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4680,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,(R Z5443 u96 96),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6258,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3553,(R Z7130 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R Z7336 u104 104),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4908,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R (R Z5750 u96 96) u120 120) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6564,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4108,Z7673,(R u15 Z315 15)⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨Z2133,Z5980,Z2133,Z2133⟩,⟨Z3199,Z6791,Z3199,Z3199⟩⟩,⟨⟨(R u90 Z504 90),(R Z4458 u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1333 90),(R Z5346 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2304,(R Z6144 u104 104),Z2304,Z2304⟩,⟨Z3351,Z6987,Z3351,Z3351⟩⟩,⟨⟨Z693,(R Z4732 u124 124),Z693,Z693⟩,⟨Z1516,(R Z5497 u124 124),Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z6306,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3595,(R Z7181 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3861,Z7423,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z4947 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1959 102),(R Z5830 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2976,(R Z6632 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u24 Z365 24),Z4172,(R Z7713 u104 104),(R u24 Z365 24)⟩,⟨Z1181,(R Z5116 u96 96),Z1181,Z1181⟩,⟨Z2178,Z6007,Z2178,Z2178⟩,⟨Z3224,Z6833,Z3224,Z3224⟩⟩,⟨⟨Z562,(R Z4532 u96 96),Z562,Z562⟩,⟨Z1367,(R (R Z5368 u86 86) u96 96),Z1367,Z1367⟩,⟨Z2352,Z6190,Z2352,Z2352⟩,⟨Z3420,Z7042,Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z4784 u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5628,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6415,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3642,Z7222,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7230,(R u1 Z6 1)⟩,⟨(R u15 Z727 15),(R (R Z4792 u42 42) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5641 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6448,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3873,Z7435,(R u84 Z179 84)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨(R u102 Z1970 102),(R Z5836 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z3001 90),(R Z6640 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4188,Z7723,(R Z400 u88 88)⟩,⟨(R u24 Z1191 24),(R Z5127 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2183,Z6016,Z2183,Z2183⟩,⟨Z3229,Z6843,Z3229,Z3229⟩⟩,⟨⟨Z577,(R (R Z4542 u96 96) u120 120),Z577,Z577⟩,⟨Z1389,(R (R Z5390 u42 42) u86 86),Z1389,Z1389⟩,⟨(R (R Z2373 u38 38) u42 42),Z6198,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R Z7250 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z4853 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z5692 u42 42),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6488,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u86 86),Z7586,(R u65 Z225 65)⟩,⟨Z1048,(R Z5004 u96 96),Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z5856,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3093 u52 52),Z6719,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u86 86),Z7762,(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),Z5168,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2231,Z6064,Z2231,Z2231⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z613,(R Z4652 u42 42),Z613,Z613⟩,⟨Z1447,(R (R Z5410 u86 86) u124 124),Z1447,Z1447⟩,⟨(R u102 Z2391 102),Z6230,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7281,(R u65 Z67 65)⟩,⟨(R u15 Z767 15),(R (R Z4887 u42 42) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1853 100),(R Z5738 u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2824 63),Z6540,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4058 u86 86),Z7648,(R u102 Z277 102)⟩,⟨Z1084,Z5042,Z1084,Z1084⟩,⟨Z2110,Z5918,Z2110,Z2110⟩,⟨(R u127 Z3166 127),Z6754,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z489,Z4356,Z489,Z489⟩,⟨(R u90 Z1322 90),(R (R Z5316 u86 86) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2273 100),Z6120,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3293 127),(R Z6964 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z5459 u96 96),Z1497,Z1497⟩,⟨Z2471,Z6270,Z2471,Z2471⟩,⟨Z3561,(R Z7153 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7349,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4917,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5819 u42 42),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2943 113),(R Z6576 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4126 u86 86),Z7688,(R u79 Z331 79)⟩,⟨(R u24 Z1136 24),(R (R Z5077 u86 86) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨Z3212,Z6819,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z519 15),(R Z4472 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1338 90),(R Z5351 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2328,Z6164,Z2328,Z2328⟩,⟨Z3359,(R Z7002 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4740 u96 96),Z702,Z702⟩,⟨(R u90 Z1533 90),(R Z5507 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2513 49),Z6326,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3615,Z7192,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z7234,(R u1 Z18 1)⟩,⟨(R u15 Z732 15),(R (R Z4797 u86 86) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5647 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z185 100),Z3880,Z7440,(R u100 Z185 100)⟩,⟨(R u84 Z1004 84),Z4962,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5841 u42 42) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z3024 63),Z6656,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4262 u86 86),(R Z7734 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1198 24),(R Z5135 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨(R u63 Z3241 63),(R Z6868 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,(R Z4550 u96 96),Z585,Z585⟩,⟨Z1394,(R (R Z5395 u86 86) u124 124),Z1394,Z1394⟩,⟨(R u102 Z2379 102),Z6204,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3460,Z7067,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R Z7258 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z754 79),(R (R Z4857 u96 96) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z5704,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,Z6496,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),(R Z4008 u96 96),Z7625,(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z5008 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,(R (R Z5860 u120 120) u124 124),Z2038,Z2038⟩,⟨(R u63 Z3125 63),Z6727,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4304 u86 86) u120 120),Z7790,(R u65 Z452 65)⟩,⟨Z1273,(R Z5174 u42 42),Z1273,Z1273⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨(R u127 Z3263 127),(R Z6910 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z617,(R Z4660 u42 42),Z617,Z617⟩,⟨Z1465,(R Z5414 u86 86),Z1465,Z1465⟩,⟨Z2397,Z6244,Z2397,Z2397⟩,⟨Z3517,Z7117,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7288,Z88⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5742 u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2852 127),Z6546,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4078 u96 96),Z7655,(R u102 Z288 102)⟩,⟨(R u24 Z1088 24),Z5046,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2116,Z5960,Z2116,Z2116⟩,⟨Z3184,Z6764,Z3184,Z3184⟩⟩,⟨⟨Z496,Z4368,Z496,Z496⟩,⟨(R u90 Z1326 90),(R (R Z5324 u86 86) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2281,Z6128,Z2281,Z2281⟩,⟨Z3319,(R Z6975 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z676,Z4708,Z676,Z676⟩,⟨Z1503,(R Z5463 u96 96),Z1503,Z1503⟩,⟨Z2479,Z6278,Z2479,Z2479⟩,⟨Z3579,Z7163,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z7357,Z141⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4937 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1913,Z5823,Z1913,Z1913⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,Z7693,(R u79 Z341 79)⟩,⟨Z1167,(R Z5084 u86 86),Z1167,Z1167⟩,⟨Z2170,Z5992,Z2170,Z2170⟩,⟨Z3217,Z6825,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z544 79),(R Z4502 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1343,(R Z5359 u86 86),Z1343,Z1343⟩,⟨Z2342,Z6172,Z2342,Z2342⟩,⟨Z3378,(R Z7021 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z711,(R Z4749 u124 124),Z711,Z711⟩,⟨Z1553,(R Z5600 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6342,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z7196,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7239,(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R Z4810 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5655 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6467 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7470 u104 104),(R u1 Z195 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4984 u42 42),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1983,(R (R Z5847 u42 42) u120 120),Z1983,Z1983⟩,⟨(R u127 Z3057 127),Z6684,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4270 u86 86) u96 96),(R Z7748 u104 104),(R u1 Z415 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5141 u42 42) u96 96),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2204,Z6038,Z2204,Z2204⟩,⟨(R u127 Z3249 127),Z6890,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z590,(R Z4624 u42 42),Z590,Z590⟩,⟨Z1413,(R (R (R Z5400 u42 42) u86 86) u120 120),Z1413,Z1413⟩,⟨(R u102 Z2383 102),Z6210,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3488,Z7080,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7267,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),Z4878,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R Z5728 u96 96),Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z6504,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z4028,Z7637,Z244⟩,⟨Z1075,Z5030,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5866 u120 120) u124 124),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3151 127),Z6736,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z470,(R (R Z4308 u86 86) u124 124),Z7811,Z470⟩,⟨Z1287,Z5179,Z1287,Z1287⟩,⟨Z2249,Z6094,Z2249,Z2249⟩,⟨(R u63 Z3267 63),Z6915,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4674,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z5432 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6252,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,(R Z7121 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7302,(R u1 Z100 1)⟩,⟨(R Z810 u96 96),(R (R Z4901 u120 120) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1886,(R (R Z5747 u96 96) u120 120),Z1886,Z1886⟩,⟨Z2912,Z6554,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4098,(R Z7669 u104 104),(R u15 Z308 15)⟩,⟨(R u24 Z1092 24),Z5050,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2125,Z5968,Z2125,Z2125⟩,⟨Z3196,Z6782,Z3196,Z3196⟩⟩,⟨⟨(R u90 Z501 90),(R Z4444 u42 42),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1330 90),(R (R Z5341 u86 86) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩,⟨⟨Z690,Z4720,Z690,Z690⟩,⟨Z1510,(R Z5493 u42 42),Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z6292,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3858,Z7390,(R (R Z164 u20 20) u36 36)⟩,⟨Z937,(R Z4944 u86 86),Z937,Z937⟩,⟨(R u102 Z1956 102),Z5827,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2961,Z6612,Z2961,Z2961⟩⟩,⟨⟨Z353,Z4160,Z7707,Z353⟩,⟨(R Z1177 u88 88),Z5090,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2175,(R Z6002 u104 104),Z2175,Z2175⟩,⟨Z3221,Z6830,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4526 u42 42) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1362,(R (R Z5365 u86 86) u96 96),Z1362,Z1362⟩,⟨Z2347,Z6184,Z2347,Z2347⟩,⟨Z3415,Z7036,Z3415,Z3415⟩⟩,⟨⟨Z717,(R Z4761 u42 42),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6408,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3637,Z7215,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,Z7243,(R u65 Z26 65)⟩,⟨(R u79 Z746 79),(R Z4836 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5661 u96 96) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),Z6474,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3966 u124 124),Z7482,(R u1 Z207 1)⟩,⟨Z1025,(R Z4988 u120 120),Z1025,Z1025⟩,⟨Z2001,(R (R Z5851 u42 42) u120 120),Z2001,Z2001⟩,⟨Z3083,Z6700,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z434 65),(R Z4284 u86 86),(R Z7753 u104 104),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5147 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,Z6054,Z2218,Z2218⟩,⟨(R u127 Z3253 127),Z6899,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z606,Z4636,Z606,Z606⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5405 u86 86) u120 120),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2387,Z6218,Z2387,Z2387⟩,⟨Z3495,Z7108,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7274 u104 104),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),(R Z4883 u42 42),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1817 u115 115),(R (R Z5734 u42 42) u96 96),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2814 63),Z6516,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4040 u120 120),Z7643,(R Z271 u38 38)⟩,⟨(R u24 Z1080 24),(R Z5036 u42 42),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2104 u42 42),Z5891,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4328 u96 96),(R Z7828 u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1318 90),Z5189,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6104,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3271 63),Z6934,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4682 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R Z5447 u42 42),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6262,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3555,Z7136,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7338,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5751 u96 96) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6566,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4110 u120 120),Z7678,(R u15 Z317 15)⟩,⟨Z1096,(R (R Z5054 u120 120) u124 124),Z1096,Z1096⟩,⟨Z2134,Z5981,Z2134,Z2134⟩,⟨Z3200,Z6806,Z3200,Z3200⟩⟩,⟨⟨(R u90 Z505 90),(R Z4460 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1334 90),(R Z5347 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2315,Z6148,Z2315,Z2315⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩,⟨⟨Z694,Z4733,Z694,Z694⟩,⟨Z1520,(R Z5500 u120 120),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6310,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3596,Z7183,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3863,Z7424,(R u84 Z173 84)⟩,⟨(R Z941 u20 20),(R Z4948 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1960 102),(R Z5832 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6634 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z366,Z4174,(R Z7714 u104 104),Z366⟩,⟨(R u24 Z1184 24),(R Z5120 u42 42),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨Z3225,Z6834,Z3225,Z3225⟩⟩,⟨⟨Z565,(R Z4534 u96 96),Z565,Z565⟩,⟨Z1371,(R (R Z5369 u86 86) u96 96),Z1371,Z1371⟩,⟨Z2358,Z6191,Z2358,Z2358⟩,⟨Z3432,(R Z7046 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z721,(R Z4786 u86 86),Z721,Z721⟩,⟨(R u24 Z1617 24),(R (R Z5635 u42 42) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2547 49),Z6416,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3644,Z7225,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34770 ok34770)
