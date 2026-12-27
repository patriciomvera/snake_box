import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s27840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 882796793678037030) (lf 57349)) (node (lf 352291) (lf 9150548910053085855760) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 9150593984532266614870) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 120952655151184) (lf 8121147495) (lf 8121147495))) (node (node (lf 1188963496839159812) (lf 136352529055772) (lf 9003002007648207601732) (lf 1188963496839159812)) (node (lf 7449468971) (lf 95668786282524) (lf 7449468971) (lf 7449468971)) (node (lf 68725718605909) (lf 882782499154460684) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 7231889363602151653384) (lf 2105567) (lf 2105567))) (node (node (lf 2214731785) (lf 123158389325888) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 11274977344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443580645) (lf 891802892548751396) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9002920912068589207564) (lf 3522847) (lf 3522847))) (node (node (lf 101715094462601) (lf 9150269686876188377104) (lf 101715094462601) (lf 101715094462601)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1004411580903374904) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 8560036937906308562980) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335431) (lf 107212047859728) (lf 1044928579286925354) (lf 1335431)) (node (lf 1368103) (lf 1008889885857382424) (lf 1368103) (lf 1368103)) (node (lf 64327672045637) (lf 120959097626716) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 122609640243282) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5033271307) (lf 131952670957680) (lf 8560280153176907939914) (lf 5033271307)) (node (lf 167130062766096) (lf 5637668892) (lf 167130062766096) (lf 167130062766096)) (node (lf 1843423) (lf 1098983321835044876) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 882780299124572168) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 1080977173353726030) (lf 5570453523) (lf 5570453523)) (node (lf 16711622825) (lf 1008926174573494362) (lf 16711622825) (lf 16711622825)) (node (lf 15638257831) (lf 90167202013220) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 7748371182666264117268) (lf 3244337) (lf 3244337))) (node (node (lf 119857170497674) (lf 92368640933904) (lf 119857170497674) (lf 119857170497674)) (node (lf 12175328519692063694914) (lf 131948912214080) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 107764957970500) (lf 16040714415) (lf 16040714415)) (node (lf 3178845) (lf 7748461263454904713252) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9463472261) (lf 89619862355984) (lf 882806689282687032) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8264961083723387158552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16711950551) (lf 1004410478170505224) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 1099005867393450088) (lf 16712114361) (lf 16712114361))) (node (node (lf 15944059559947) (lf 100066497347638) (lf 9003056064037875679324) (lf 15944059559947)) (node (lf 1466533) (lf 1008926169741606940) (lf 1466533) (lf 1466533)) (node (lf 876647) (lf 891794096455729172) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8560280116893024223240) (lf 3293443) (lf 3293443))) (node (node (lf 46730922074117) (lf 981902379597906006) (lf 46730922074117) (lf 46730922074117)) (node (lf 8657575993) (lf 963865983540789294) (lf 8657575993) (lf 8657575993)) (node (lf 16175145189) (lf 105014501179430) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 828743700665794580) (lf 3522875) (lf 3522875))) (node (node (lf 778263) (lf 819734301314039824) (lf 778263) (lf 778263)) (node (lf 13557596300) (lf 1117005965339295822) (lf 13557596300) (lf 13557596300)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 8560181053094384680996) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 107212585271320) (lf 8117459212916736180292) (lf 4764917767)) (node (lf 1044936279962452104) (lf 9150512885654113337368) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 104576584825608357357961242) (lf 122604674187272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 666607517010395144) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5301985295) (lf 13086916666) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476094877844) (lf 1080959579355742254) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1925315) (lf 105013293449236) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 7231862344203410636812) (lf 3277077) (lf 3277077))) (node (node (lf 14429659287) (lf 1117024662070427760) (lf 14429659287) (lf 14429659287)) (node (lf 11953940565910645915652) (lf 100061195796534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 1044940128319766570) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 9002920916466635718676) (lf 3227975) (lf 3227975))) (node (node (lf 2214830105) (lf 1116971880478670864) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1080981565829988436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1099000917913403462) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 9002956954059747770404) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 117658683621443) (lf 990883183661285414) (lf 548869)) (node (lf 1400995) (lf 9150566924451595370512) (lf 1400995) (lf 1400995)) (node (lf 133605361344659) (lf 9150593986731289870426) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986798647) (lf 127558314950736) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731907717) (lf 95668787241006) (lf 108858899562566) (lf 9731907717)) (node (lf 131403384971431) (lf 123156577386524) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555767837) (lf 1004411577950584844) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 801715505831755784) (lf 2023663) (lf 2023663))) (node (node (lf 88520417976457) (lf 136352529055808) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 131952670539840) (lf 35737953558553) (lf 35737953558553)) (node (lf 15369543845) (lf 1004413778584485924) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 76973062357004) (lf 3260709) (lf 3260709))) (node (node (lf 12416393365) (lf 79169132396560) (lf 12416393365) (lf 12416393365)) (node (lf 13356277897) (lf 136347495432250) (lf 13356277897) (lf 13356277897)) (node (lf 7449927759) (lf 1004418177973239864) (lf 7449927759) (lf 7449927759)) (node (lf 3391829) (lf 7453250307880231714852) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 927848735286345744) (lf 909824986633027634) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 783718704340123672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12544308438262509879316) (lf 1004379691844468744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 1044956072647655516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033385995) (lf 136350717116483) (lf 990907372917112912) (lf 5033385995)) (node (lf 63225878470707) (lf 963883575726948380) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843297) (lf 1004392886789505044) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 9002893888271801679880) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161191059) (lf 117658683621460) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 123156577615968) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 1099000915631702052) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 9002749779680795328532) (lf 3195187) (lf 3195187))) (node (node (lf 51129237020685) (lf 1080956279210246160) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 1008923970718318656) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 1004418178778546244) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375457) (lf 7305793448880598712356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 107213659242520) (lf 945857082321141816) (lf 10000375941)) (node (lf 101716168335497) (lf 1116976278525132824) (lf 101716168335497) (lf 101716168335497)) (node (lf 16711868569) (lf 1004413776705437704) (lf 16711868569) (lf 16711868569)) (node (lf 9445854497302812360888) (lf 6051162634893771505672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1206980094371930116) (lf 927841589735833654) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443138213) (lf 1117015860944044060) (lf 16443138213) (lf 16443138213)) (node (lf 876579) (lf 1004413777510744084) (lf 876579) (lf 876579)) (node (lf 3178761) (lf 1098953083654602760) (lf 3178761) (lf 3178761))) (node (node (lf 10268876947) (lf 117658683932758) (lf 10268876947) (lf 10268876947)) (node (lf 581699) (lf 1116988373153087534) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 1044957720237375526) (lf 16712081641) (lf 16712081641)) (node (lf 3440961) (lf 828743702544842772) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 108858027147334) (lf 8255332435) (lf 8255332435)) (node (lf 3342697) (lf 7748542328248197529636) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 10939219996) (lf 8117477227315245695044) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 8043744270026546003992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 9002677715489687502856) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11745222795) (lf 119859854393402) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 100066832941110) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929278100447367282850) (lf 1099000914557960212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 738667311950757900) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 684626310076760080) (lf 14429642887) (lf 14429642887)) (node (lf 56630687948871) (lf 927841584434233398) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 1098983323848310826) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 81371108868116) (lf 3195211) (lf 3195211))) (node (node (lf 2214797329) (lf 8043708236831480463376) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192721) (lf 119855089664084) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415253) (lf 1004418179181199434) (lf 68727329415253) (lf 68727329415253)) (node (lf 3506553) (lf 1044925280752042020) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619861569552) (lf 7453313361573549899818) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 1008885489690476560) (lf 160535408844834) (lf 160535408844834)) (node (lf 1089990970752647314) (lf 1080987064193646688) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 134148203995216) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268844169) (lf 11274813475) (lf 1044943972449714246) (lf 10268844169)) (node (lf 1071961176664260774) (lf 95661806960668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839366271999406669852) (lf 945832893937762316) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958079) (lf 7453313342881852227592) (lf 1958079) (lf 1958079))) (node (node (lf 87970662170764) (lf 113260637093966) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405189058732695576) (lf 1008919577503727694) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7986815079) (lf 945860936114782244) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1044912086612508684) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 981863889643995152) (lf 1269787) (lf 1269787)) (node (lf 1908933) (lf 113255335444544) (lf 1908933) (lf 1908933)) (node (lf 16175194347) (lf 105015709368376) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 765702103854563364) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 963877532305375248) (lf 1044932977064804402) (lf 2483101701)) (node (lf 100616656707719) (lf 1008898685709058072) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834326425623) (lf 860277697908342792) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125199416) (lf 122610311331932) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624254603) (lf 95662008434734) (lf 1044956066809086032) (lf 13624254603)) (node (lf 12282388627) (lf 117653516222492) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095471648) (lf 1004396185324437524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 8117477194329896861704) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161240211) (lf 119859854393428) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 819750793988456494) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1621361843598311524) (lf 1004400584578973734) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359031) (lf 9002758786880050085908) (lf 3359031) (lf 3359031))) (node (node (lf 10478164980977407000588) (lf 783705503892357136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14698504331) (lf 123153624596544) (lf 14698504331) (lf 14698504331)) (node (lf 7584194641) (lf 1044942878508122180) (lf 7584194641) (lf 7584194641)) (node (lf 3514795) (lf 8117450188125295378468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 927848735823216664) (lf 1098979471933440056) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 1080947480969347096) (lf 128105521160357) (lf 128105521160357)) (node (lf 2039961) (lf 1004418174752014344) (lf 2039961) (lf 2039961)) (node (lf 8389615675) (lf 7453115184498247565320) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187981) (lf 1080963977066709046) (lf 1187981) (lf 1187981)) (node (lf 2007225) (lf 136347764326428) (lf 2007225) (lf 2007225)) (node (lf 1990885) (lf 945860935041040404) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 666609716033650700) (lf 3293449) (lf 3293449))) (node (node (lf 1677910035) (lf 119857707188314) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 1099000915765919782) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 7748515297854340235284) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 1080943082922786832) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 8855419053356566134862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 990900776048754758) (lf 16846332147) (lf 16846332147)) (node (lf 3260781) (lf 945846087204864036) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11208417415) (lf 10939432988) (lf 1044942872669454404) (lf 11208417415)) (node (lf 1400997) (lf 8855419023669752184856) (lf 1400997) (lf 1400997)) (node (lf 8191345281055680184474) (lf 738667311078342668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 7453223270889304653832) (lf 1056863) (lf 1056863))) (node (node (lf 13892968591) (lf 136352529055802) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 1008906383364194358) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258181) (lf 1004396186398179364) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 828739302619283468) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301653) (lf 684626312090026000) (lf 31337759301653) (lf 31337759301653)) (node (lf 12027664488512300269574) (lf 1080963973643927606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 945860937054306354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 9003001981259928535060) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 963849490866536464) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756624) (lf 1117024657037197396) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13724936103172250681444) (lf 1044957722653294666) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375485) (lf 801731998506172454) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 878297594512916496) (lf 8560172049193664806954) (lf 1335429)) (node (lf 11342749829) (lf 783709901133414424) (lf 11342749829) (lf 11342749829)) (node (lf 51132995624981) (lf 122606687084582) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 13087604820) (lf 111057922818122) (lf 1138699)) (node (lf 4362461201) (lf 100061195714588) (lf 4362461201) (lf 4362461201)) (node (lf 794719) (lf 1044957718492545036) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 8560117987306438590472) (lf 8658067577) (lf 8658067577))) (node (node (lf 1543675923) (lf 981897979403911246) (lf 1543675923) (lf 1543675923)) (node (lf 101717107875993) (lf 131952670539860) (lf 101717107875993) (lf 101717107875993)) (node (lf 7986798663) (lf 1004423674189283364) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 6789140490831622602772) (lf 3162411) (lf 3162411))) (node (node (lf 6107127819) (lf 79173158928400) (lf 6107127819) (lf 6107127819)) (node (lf 127556637982856) (lf 1117005965339246656) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 7231952429390097743908) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 882806687403638840) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 8855220865286147522584) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430134471) (lf 1004393985495842824) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 127550597431391) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624369291) (lf 1080959579020197934) (lf 1099005860212703312) (lf 13624369291)) (node (lf 1089971177395601554) (lf 136347495596060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1153045214564941984) (lf 860288693830090772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 74774039101448) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 131952334995540) (lf 15944596496403) (lf 15944596496403)) (node (lf 516151) (lf 95663149236270) (lf 516151) (lf 516151)) (node (lf 16175145191) (lf 1004410480183771174) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 9002776801278559600660) (lf 3359035) (lf 3359035))) (node (node (lf 778273) (lf 8264925050528321617936) (lf 778273) (lf 778273)) (node (lf 14832722061) (lf 963883575726997582) (lf 14832722061) (lf 14832722061)) (node (lf 16175186152) (lf 107759388057668) (lf 16175186152) (lf 16175186152)) (node (lf 3228003) (lf 7453376408669798318116) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 9003002001051137835064) (lf 2617319431)) (node (lf 1044936279962468516) (lf 7896134288639582126104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 67626206978131) (lf 1044909887320743944) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315739) (lf 630578721870413832) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 13086752826) (lf 3154255887) (lf 3154255887)) (node (lf 1351829) (lf 927837192024866862) (lf 1351829) (lf 1351829)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 6125057699778824273932) (lf 3260685) (lf 3260685))) (node (node (lf 5838921751) (lf 1117015863829921888) (lf 5838921751) (lf 5838921751)) (node (lf 1459221260487139394) (lf 1080959576402952238) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 7748524305053594992660) (lf 3293509) (lf 3293509))) (node (node (lf 1826967) (lf 963849490866372624) (lf 1826967) (lf 1826967)) (node (lf 1071978770998051014) (lf 9150666037728258162766) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 108864469827654) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 1098968476817162276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 119857706909724) (lf 945863681135755332) (lf 9739988966106397196292)) (node (lf 11409850508) (lf 1008889887736987672) (lf 11409850508) (lf 11409850508)) (node (lf 1810525) (lf 860280996711710732) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 9002749773083725561864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44531361898505) (lf 13086916672) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418983) (lf 11274813498) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 882810541331480612) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598996) (lf 7895891089861657165840) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15503843527) (lf 8855401025763917086774) (lf 15503843527) (lf 15503843527)) (node (lf 1639378441399517284) (lf 105015306715186) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 6789149506826970382372) (lf 3211601) (lf 3211601))) (node (node (lf 15100813457) (lf 1116971880478834704) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 8855419057754612645974) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 1098989372571549770) (lf 16712114405) (lf 16712114405)) (node (lf 3539325) (lf 882796791798988838) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 891803991053746214) (lf 90117)) (node (lf 417827) (lf 963849493416689680) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 1008923972597448790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 122610311200848) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731907719) (lf 10939760668) (lf 1044942872938086468) (lf 9731907719)) (node (lf 7449468967) (lf 100066832859164) (lf 7449468967) (lf 7449468967)) (node (lf 51133398294557) (lf 1004410478438940684) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 765686708812726280) (lf 2105535) (lf 2105535))) (node (node (lf 44532435656713) (lf 131952334995520) (lf 44532435656713) (lf 44532435656713)) (node (lf 9076653869361651826838) (lf 117659019165760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241445) (lf 1004411579561197604) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 945832893065330700) (lf 3178789) (lf 3178789))) (node (node (lf 88520954912905) (lf 684626316519211024) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489704943750) (lf 1080963974449463350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 105015709139000) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 747687705345048612) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597575) (lf 89619861864464) (lf 7231952437086679138354) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1080947480969052184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132995510293) (lf 127558314950719) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393785) (lf 1098993765584617535) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2885804043) (lf 131952670539843) (lf 9003002010946742485066) (lf 2885804043)) (node (lf 167133283991568) (lf 123151745286172) (lf 167133283991568) (lf 167133283991568)) (node (lf 1827035) (lf 1098955282677751820) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7748515291257270468616) (lf 8658034785) (lf 8658034785))) (node (node (lf 10134659219) (lf 1117005970372755534) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1080983768611553370) (lf 16711622809) (lf 16711622809)) (node (lf 16040911015) (lf 122606553235492) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 8117306064141126238228) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 927833891879370768) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175256455500754599946) (lf 136347495596096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 107758515519556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244381) (lf 8117396144929766834212) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000343173) (lf 79173159247888) (lf 9002893914660080746552) (lf 10000343173)) (node (lf 101716168335525) (lf 8855256894083166552088) (lf 101716168335525) (lf 101716168335525)) (node (lf 15101255833) (lf 891817738707189768) (lf 15101255833) (lf 15101255833)) (node (lf 17249018089) (lf 134153237332076) (lf 17249018089) (lf 17249018089))) (node (node (lf 1206973497100812292) (lf 107214597996598) (lf 1099005860212736104) (lf 1206973497100812292)) (node (lf 1466517) (lf 1080983764853276700) (lf 1466517) (lf 1466517)) (node (lf 942183) (lf 1004411578487455764) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 990866692060708872) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 1080981569252753494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11806492703664705568800) (lf 981880382318706734) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 122606687223846) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 7748461254658811691028) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 819734302656217104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14765605004) (lf 113258019848270) (lf 14765605004) (lf 14765605004)) (node (lf 7852679251) (lf 909835989198389318) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 891802893421166628) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 13087604764) (lf 891820485607211076) (lf 4765048839)) (node (lf 1400875) (lf 1008889885857841176) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 1098983321566609416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 7748299118475156291592) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731956875) (lf 117658683621434) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1116988376374771758) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 81371108990996) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7305649320498383061004) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 131952335093872) (lf 12282159251) (lf 12282159251)) (node (lf 1876165) (lf 1008906378532094006) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1044957720505810986) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 945837291111841812) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 79173159223312) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 117656066375764) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 111057050402890) (lf 2007157) (lf 2007157)) (node (lf 3375481) (lf 8560280132286187012132) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 90119) (lf 119857706909763) (lf 1044926379995037734) (lf 90119)) (node (lf 1466531) (lf 981863891926204432) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 1008926171620704346) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 12818677840) (lf 7986667575) (lf 7986667575))) (node (node (lf 92919001325701) (lf 95668786454574) (lf 1098987168514834502) (lf 92919001325701)) (node (lf 131403384971407) (lf 131952670539804) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057693) (lf 909832137485139980) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 801715507710803976) (lf 2023647) (lf 2023647))) (node (node (lf 720655664502898824) (lf 10939760704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 136350717116480) (lf 66524816023607) (lf 66524816023607)) (node (lf 1099005867796758692) (lf 105014366961700) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309861) (lf 1098955282677628940) (lf 3309861) (lf 3309861))) (node (node (lf 101715631349897) (lf 927820693310242832) (lf 101715631349897) (lf 101715631349897)) (node (lf 1908935) (lf 1008919572671742010) (lf 1908935) (lf 1908935)) (node (lf 7449927727) (lf 1004423675531460664) (lf 7449927727) (lf 7449927727)) (node (lf 3424597) (lf 765702101975515172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 89619862028304) (lf 8560199075189475590194) (lf 1089541)) (node (lf 100617059377319) (lf 819747501359153176) (lf 100617059377319) (lf 100617059377319)) (node (lf 12544308438262509764628) (lf 860268901815189512) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 1044956066809110620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5033517067) (lf 13087604860) (lf 1044950569250865232) (lf 5033517067)) (node (lf 11289668611578869858322) (lf 1008919572671741980) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 70925010313297) (lf 860278798225293332) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657838145) (lf 891787498379329544) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013723795) (lf 117660831105108) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 1117024660258488432) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282196226605860044900) (lf 860280998456541222) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 6789149498030877360148) (lf 3277107) (lf 3277107))) (node (node (lf 10477894764999764770828) (lf 1116985076229275664) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15772278987) (lf 1080981565829988416) (lf 15772278987) (lf 15772278987)) (node (lf 7584194665) (lf 990899682979577924) (lf 7584194665) (lf 7584194665)) (node (lf 3408225) (lf 7453367401470543560740) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 107212584730648) (lf 990893079265935416) (lf 13221601413)) (node (lf 128105521160359) (lf 927825091357048856) (lf 128105521160359) (lf 128105521160359)) (node (lf 2040033) (lf 74773166686216) (lf 2040033) (lf 2040033)) (node (lf 2056315) (lf 6789032397843495747592) (lf 2056315) (lf 2056315))) (node (node (lf 9731940491) (lf 927848737836482614) (lf 9731940491) (lf 9731940491)) (node (lf 16443138197) (lf 123153624596508) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 105013293219860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 6051198665889813790732) (lf 3211529) (lf 3211529))) (node (node (lf 10268876933) (lf 117660831416406) (lf 10268876933) (lf 10268876933)) (node (lf 614467) (lf 95665833639982) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 105014501408806) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 9002839851673342902292) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 819734305340571664) (lf 1564833) (lf 1564833)) (node (lf 44535523139655) (lf 9150548944137946316878) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 122608834707526) (lf 8255332403) (lf 8255332403)) (node (lf 3178861) (lf 8560199067492894195748) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 13086703644) (lf 9002920942854914785348) (lf 13355786375)) (node (lf 11745452171) (lf 8265105198911463276568) (lf 11745452171) (lf 11745452171)) (node (lf 121510733373595) (lf 666609717040283660) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 6789140484234552836104) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892706443) (lf 123158389325882) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 927841590071377974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 860278799299035172) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 747674509326467084) (lf 3490073) (lf 3490073))) (node (node (lf 14429905047) (lf 756688309945827344) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 8265069186607118663734) (lf 47834057990151) (lf 47834057990151)) (node (lf 1126030764498567338) (lf 1098971775352168490) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244363) (lf 1098959680724140052) (lf 3244363) (lf 3244363))) (node (node (lf 4362346521) (lf 8855364976076177129488) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756686) (lf 1080987063388209236) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727597867109) (lf 1004423676739420234) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539321) (lf 9003056033251550101540) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 92369916657680) (lf 7305793452179133595690) (lf 1106053)) (node (lf 1315106069256880132) (lf 9150666003643397701648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 1117015861212676192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 134155384815696) (lf 16577880279) (lf 16577880279))) (node (node (lf 11342585993) (lf 11275624512) (lf 1098987168515063878) (lf 11342585993)) (node (lf 1071961176664260750) (lf 95663149137948) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101305051) (lf 1004423672578670604) (lf 15101305051) (lf 15101305051)) (node (lf 1827007) (lf 828737103596027912) (lf 1827007) (lf 1827007))) (node (node (lf 87970662170760) (lf 113262784577614) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416639145) (lf 1080977171541786702) (lf 12416639145) (lf 12416639145)) (node (lf 7047274567) (lf 945846088077295652) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 9003056020057410568204) (lf 3260711) (lf 3260711))) (node (node (lf 3959660571) (lf 1008885487810871312) (lf 3959660571) (lf 3959660571)) (node (lf 1613961) (lf 963883575726948416) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 101162318291000) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 9002776810074652622884) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 981874338628845584) (lf 97863783284786) (lf 4630585349)) (node (lf 127005875314855) (lf 1080956279747117080) (lf 127005875314855) (lf 127005875314855)) (node (lf 65426780905495) (lf 738665112055087112) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 1098999268176199772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476787339) (lf 107214061174830) (lf 120953527566416) (lf 11476787339)) (node (lf 16308953267) (lf 119852807913500) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450596896) (lf 860285395295158292) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303889133792) (lf 945830694042075144) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14161436819) (lf 123151745450019) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 819750795330633774) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 860288695038050342) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424567) (lf 6789167512429386874900) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875768844) (lf 783705504295010320) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634058124478159274122) (lf 1117024657037197376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161873) (lf 1044942872669577284) (lf 7584161873) (lf 7584161873)) (node (lf 3539297) (lf 8560172045895129923620) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 963859940656201752) (lf 8117513249515194957880) (lf 1105927)) (node (lf 128104447385737) (lf 1116976278525181976) (lf 128104447385737) (lf 128104447385737)) (node (lf 136354475983000) (lf 990866691188293640) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255266907) (lf 630578719991365640) (lf 8255266907) (lf 8255266907))) (node (node (lf 1155205) (lf 1080971125167358006) (lf 1155205) (lf 1155205)) (node (lf 12416491669) (lf 819750800967778350) (lf 12416491669) (lf 12416491669)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 7748299120674179547148) (lf 3326217) (lf 3326217))) (node (node (lf 1677910023) (lf 119859854671962) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 8117450179329202356244) (lf 3195205) (lf 3195205))) (node (node (lf 1826971) (lf 79173159174160) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 8855446074954330406990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1004423676470984774) (lf 16443662547) (lf 16443662547)) (node (lf 3309933) (lf 990882084149657636) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 13086916636) (lf 107759387934788) (lf 13356032135)) (node (lf 11476967565) (lf 981868289972715544) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029675162) (lf 1004392886252634124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 738665111048454152) (lf 1007735) (lf 1007735))) (node (node (lf 7600842263877932630150) (lf 10939760698) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1080963977402253366) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258149) (lf 860285396368900132) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 7305793435686459179020) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301641) (lf 684626312492679184) (lf 31337759301641) (lf 31337759301641)) (node (lf 12027736546106338197510) (lf 1116992771199762486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 1004423675128807474) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 1044916484659019796) (lf 3359055) (lf 3359055))) (node (node (lf 6510092321) (lf 981863889644453904) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 131949717749844) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 111063493083210) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3391869) (lf 7231952430489609371686) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 819744752043212816) (lf 8117477213021594533930) (lf 1597573)) (node (lf 11342749829) (lf 819738698689249304) (lf 11342749829) (lf 11342749829)) (node (lf 64327135158341) (lf 105014501302310) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 1006739467) (lf 119859855032410) (lf 1098989367538090058) (lf 1006739467)) (node (lf 7583834159) (lf 1080963973643681820) (lf 7583834159) (lf 7583834159)) (node (lf 778331) (lf 105012756578316) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 828737105475076104) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 1008919577168183374) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 136350717116500) (lf 136901614297257) (lf 136901614297257)) (node (lf 6912794663) (lf 1044940127917113380) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 7231862348601457147924) (lf 3195179) (lf 3195179))) (node (node (lf 6107389979) (lf 783718703803252752) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 113258019799104) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791)) (node (lf 3440987) (lf 7305739405685070168100) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1080971122617221136) (lf 7748515317645549535288) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 819738698957897752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430134423) (lf 1004400582565707784) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 127558314983528) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13624500363) (lf 1080959575597277230) (lf 134148204101712) (lf 13624500363)) (node (lf 1515699) (lf 8322187292) (lf 1515699) (lf 1515699)) (node (lf 843877) (lf 882810540257738772) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1098953083654373384) (lf 3227907) (lf 3227907))) (node (node (lf 46730922074131) (lf 131954482479188) (lf 46730922074131) (lf 46730922074131)) (node (lf 516143) (lf 1080959575597203502) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 1004411579695415334) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 7231952420594004721684) (lf 3391803) (lf 3391803))) (node (node (lf 221207) (lf 8855220860888101011472) (lf 221207) (lf 221207)) (node (lf 14832672909) (lf 981897974504915022) (lf 14832672909) (lf 14832672909)) (node (lf 17181843694) (lf 122608700719172) (lf 17181843694) (lf 17181843694)) (node (lf 3260771) (lf 891802891542118436) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4764803079) (lf 1116982327987077144) (lf 1044936275868319800) (lf 4764803079)) (node (lf 1044928033423917192) (lf 8043708241229526974488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133398278171) (lf 1044957718224109576) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 6051198663690790535176) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 113260637044794) (lf 5301739535) (lf 5301739535)) (node (lf 2007205) (lf 95668786593838) (lf 2007205) (lf 2007205)) (node (lf 1892547) (lf 1044940126843371540) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 1117015865977405536) (lf 10268893331) (lf 10268893331)) (node (lf 1459212463387459588) (lf 100059853570102) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 9002902902068126203924) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 981863889644290064) (lf 1564815) (lf 1564815)) (node (lf 999912930287337614) (lf 1080977168588996686) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 108858899685446) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 8117513238520078680100) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9739988966106397196292) (lf 119859854393372) (lf 9002956971651933814852) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9150666008041444212760) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 860285394758287372) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 7231871349203642138632) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 117660831105088) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 131952670539834) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564549) (lf 882795693293994020) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9002893890470824935436) (lf 3408159) (lf 3408159))) (node (node (lf 10330428900450345598984) (lf 8043465042451602014224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13893165191) (lf 8265123229802647207990) (lf 13893165191) (lf 13893165191)) (node (lf 1639378441600868452) (lf 1098983324385181746) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 7231871364596804927524) (lf 3244369) (lf 3244369))) (node (node (lf 123156108083344) (lf 79173159387152) (lf 123156108083344) (lf 123156108083344)) (node (lf 50033618214931) (lf 9150566962934502342742) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 1099000918181838922) (lf 136355885498596) (lf 136355885498596)) (node (lf 3359103) (lf 7748515307749944885286) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 909818389563260966) (lf 155653)) (node (lf 1351843) (lf 8265123208911926280208) (lf 1351843) (lf 1351843)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 127556167467088) (lf 8121147447) (lf 8121147447))) (node (node (lf 92919001325703) (lf 13087244316) (lf 1098986069003436100) (lf 92919001325703)) (node (lf 61026049777679) (lf 11274813468) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725718605853) (lf 891817738975625228) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8117333079141820743688) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 131954482479168) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 119858042454080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 909832139095752740) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 990868890010124300) (lf 3195173) (lf 3195173))) (node (node (lf 10805780629) (lf 92368640638992) (lf 10805780629) (lf 10805780629)) (node (lf 1630405) (lf 5637668922) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 122607895183416) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 6789167521225479897124) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204363) (lf 107212047908880) (lf 828760193340211250) (lf 1204363)) (node (lf 10847144912193109418018) (lf 1116976278524887064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327672045589) (lf 127556167467103) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 1098993770618060882) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033287691) (lf 131954482937968) (lf 1044946171472969802) (lf 5033287691)) (node (lf 167133284139024) (lf 131948912050204) (lf 167133284139024) (lf 167133284139024)) (node (lf 1827031) (lf 860277698713649172) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 8117450172732132589576) (lf 8658034753) (lf 8658034753))) (node (node (lf 10403094675) (lf 113260637421646) (lf 10403094675) (lf 10403094675)) (node (lf 136901614182553) (lf 1080987067146436704) (lf 136901614182553) (lf 136901614182553)) (node (lf 16577781927) (lf 1098983323445657636) (lf 16577781927) (lf 16577781927)) (node (lf 3326257) (lf 8560027921910960783380) (lf 3326257) (lf 3326257))) (node (node (lf 51129237069845) (lf 92368641097744) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175328513094792527882) (lf 8322187328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 122608700489796) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 8560118002699601379364) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11074084997) (lf 107212048400400) (lf 891813886658396216) (lf 11074084997)) (node (lf 92919941079177) (lf 9150404799263056248856) (lf 92919941079177) (lf 92919941079177)) (node (lf 2040023) (lf 1004411577682149384) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 134148204101727) (lf 17249018041) (lf 17249018041))) (node (node (lf 1206980094371930122) (lf 100066497396790) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 2007219) (lf 119855089664028) (lf 2007219) (lf 2007219)) (node (lf 843811) (lf 909832138022010900) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 9003001974662858768392) (lf 3326211) (lf 3326211))) (node (node (lf 10182981044251920580612) (lf 1080981571400237142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 1008901980485582894) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 1004418176765280294) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375425) (lf 8117396136133673811988) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 7896026197850478526480) (lf 1319067) (lf 1319067)) (node (lf 120959836651660) (lf 8043744299713359953998) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 909835982755938374) (lf 7852679219) (lf 7852679219)) (node (lf 3228009) (lf 9002902910864219226148) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9597689991) (lf 100066497314844) (lf 9002902928456405270596) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 1080947480969510936) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510733439179) (lf 1098953083654496264) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745239183) (lf 117660831105082) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 95668786921518) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 122605479493652) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 738667310071709708) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 131954482577520) (lf 14429642899) (lf 14429642899)) (node (lf 1613957) (lf 1080963973643763766) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 105014769844266) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 990873288056635412) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 927820693713305616) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 1008926169741606996) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 122609103142986) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424633) (lf 990882085223497764) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 136352529055779) (lf 1098969576328790054) (lf 155655)) (node (lf 1351717) (lf 8855446040869469945872) (lf 1351717) (lf 1351717)) (node (lf 981902380672499858) (lf 1080983765658763354) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 7248535632) (lf 16712130803) (lf 16712130803))) (node (node (lf 11342520453) (lf 107214062026798) (lf 9002956972751445442630) (lf 11342520453)) (node (lf 131403384938639) (lf 136350717116444) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 1004413776973873164) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 7231952413996934955016) (lf 2023615) (lf 2023615))) (node (node (lf 720655664502898824) (lf 13087244352) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 11275305024) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 90166329475108) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9002956940865608237068) (lf 3326245) (lf 3326245))) (node (node (lf 12416393353) (lf 79170474573840) (lf 12416393353) (lf 12416393353)) (node (lf 1630345) (lf 1080977167783411770) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 1044940129259290680) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 8117333094534983532580) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 107212048072720) (lf 945853783786258482) (lf 872488965)) (node (lf 96218610196615) (lf 92369177804824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1761367) (lf 666607518017028104) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 1044957723861254236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9597722763) (lf 95661806960675) (lf 115455969345616) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 1080977167783411740) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695248) (lf 1004393986301149204) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018097) (lf 8117459179931387346952) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 119852807913507) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 131952670638192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282196226605860044900) (lf 1004396186532397094) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 7231871355800711905300) (lf 3309875) (lf 3309875))) (node (node (lf 10478164982626875818004) (lf 92368641425424) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893197963) (lf 1080987063388209216) (lf 13893197963) (lf 13893197963)) (node (lf 70926084186193) (lf 990899676537126980) (lf 70926084186193) (lf 70926084186193)) (node (lf 3440993) (lf 882795692287361060) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 89620398735384) (lf 1044936275599687736) (lf 11074183301)) (node (lf 128104447402121) (lf 83568521379864) (lf 128104447402121) (lf 128104447402121)) (node (lf 1843353) (lf 122604673957896) (lf 1843353) (lf 1843353)) (node (lf 8389615731) (lf 7231754255613330292744) (lf 8389615731) (lf 8389615731))) (node (node (lf 1155211) (lf 100066497560630) (lf 1155211) (lf 1155211)) (node (lf 1515685) (lf 1117024657037197340) (lf 1515685) (lf 1515685)) (node (lf 1892581) (lf 81370236452884) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 6789068428839538032652) (lf 3227913) (lf 3227913))) (node (node (lf 83572884127876) (lf 1080983768276009050) (lf 83572884127876) (lf 83572884127876)) (node (lf 680003) (lf 1080959575597416494) (lf 680003) (lf 680003)) (node (lf 16175145129) (lf 122606687453222) (lf 16175145129) (lf 16175145129)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 79169132642320) (lf 1826977) (lf 1826977)) (node (lf 61028331806791) (lf 963883578277150798) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 945864779774967878) (lf 7718199347) (lf 7718199347)) (node (lf 3195245) (lf 909817291930681380) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208351879) (lf 13086752796) (lf 945863679390908484) (lf 11208351879)) (node (lf 15772016811) (lf 8855401009271242670104) (lf 15772016811) (lf 15772016811)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498824900700) (lf 7231862342004387381256) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 11745222791) (lf 131952334995514) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 100066833104950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 1004393987374891044) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 801717704855011340) (lf 3522841) (lf 3522841))) (node (node (lf 7896026202252887867526) (lf 6420151563962208682000) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687883271) (lf 9150512902146787754038) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 8117513229723985657876) (lf 3260747) (lf 3260747))) (node (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 1513262256791076880) (lf 1117015860944044116) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727597867093) (lf 1044946177043005514) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 1098968476817391652) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 107213659176976) (lf 7453367404769078444074) (lf 1138821)) (node (lf 1315106069256880132) (lf 1080943083728535568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995625029) (lf 1117024657305698416) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 990907379560972370) (lf 16577880247) (lf 16577880247))) (node (node (lf 11342651529) (lf 11274838080) (lf 990902974870585418) (lf 11342651529)) (node (lf 1071961176664227982) (lf 1080959575597105180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034196186) (lf 1044940126306500620) (lf 15034196186) (lf 15034196186)) (node (lf 9445859000902036996286) (lf 7748461248061741924360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662154376) (lf 963883580894396494) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416639129) (lf 1117005968560816206) (lf 12416639129) (lf 12416639129)) (node (lf 7047274535) (lf 1004418176631062564) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 1080943082922541072) (lf 6107144219) (lf 6107144219)) (node (lf 15637979273) (lf 1008919572671742016) (lf 15637979273) (lf 15637979273)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 6789203550022498926628) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 1008895936393117712) (lf 1044932977333436466) (lf 1409392645)) (node (lf 100617059360903) (lf 1116985076766146584) (lf 100617059360903) (lf 100617059360903)) (node (lf 12618104422856248672278) (lf 1004392885984198664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 1099000919389798492) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624270987) (lf 107214061338670) (lf 1098999263142838352) (lf 13624270987)) (node (lf 16308920467) (lf 123151745450012) (lf 16308920467) (lf 16308920467)) (node (lf 17248821469) (lf 1004400583371014164) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 990866690986868744) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 123156241842260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 8855256906177794457646) (lf 532543) (lf 532543)) (node (lf 1621361844068098148) (lf 1004403883113906214) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506487) (lf 7231889370199221420052) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 783705505637187600) (lf 270363) (lf 270363)) (node (lf 14832722117) (lf 131949717749824) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541480) (lf 1044957722250641476) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162467) (lf 882795694166409252) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 945857084065988664) (lf 1006706695)) (node (lf 128105521160329) (lf 83571205734424) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 8117197971152999383048) (lf 8255266875) (lf 8255266875))) (node (node (lf 1171471) (lf 100066497888310) (lf 1171471) (lf 1171471)) (node (lf 16443187365) (lf 95668786380846) (lf 16443187365) (lf 16443187365)) (node (lf 1876131) (lf 990896931314827284) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 8559955859918876213260) (lf 3195149) (lf 3195149))) (node (node (lf 3691192343) (lf 1080987066810892384) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 860288695306485802) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 882786898073387028) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 927820693310537744) (lf 1237135) (lf 1237135)) (node (lf 131405532717199) (lf 9150593980134220103758) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 1044943972181205062) (lf 16443662515) (lf 16443662515)) (node (lf 3342701) (lf 1044925280483409956) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 117658683621404) (lf 1098986069003206724) (lf 7305658333200028598407)) (node (lf 1400973) (lf 8855446045267516456984) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029609626) (lf 860278797688422412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 8117306057544056471560) (lf 1007711) (lf 1007711))) (node (node (lf 1187857) (lf 13087244346) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1116992774421282870) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852630117) (lf 1004400584444756004) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 882782498147827724) (lf 3490077) (lf 3490077))) (node (node (lf 31337759285257) (lf 7600743184681767469072) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736550504384708614) (lf 100063880314934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639371844329750628) (lf 1044940128856637490) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 9003056024455457079316) (lf 3490127) (lf 3490127))) (node (node (lf 10805780625) (lf 1008885487811330064) (lf 10805780625) (lf 10805780625)) (node (lf 50033618231379) (lf 136347764326484) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 111057922941002) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3416479) (lf 828753596270444582) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 878301992559493136) (lf 9002920928561263624234) (lf 1138823)) (node (lf 1351813) (lf 83567178907672) (lf 1351813) (lf 1351813)) (node (lf 46734814781461) (lf 122608834625599) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 1044957723190165586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812045835) (lf 123158389915744) (lf 8117513259410799607882) (lf 1812045835)) (node (lf 7583686673) (lf 1116992771199516700) (lf 7583686673) (lf 7583686673)) (node (lf 778327) (lf 76973062479884) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 9002839845076273135624) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 1008919579315667022) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297241) (lf 11275305044) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040927463) (lf 1044957720103157796) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 7305649324896429572116) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 819747500822282256) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 119852807913536) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 7453313358275015016484) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 1116999919636250640) (lf 8117450199120411656248) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 7600878297068635340824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 1099005865245966440) (lf 17249018101) (lf 17249018101))) (node (node (lf 7453250302387237781643) (lf 1080971124630487086) (lf 9003002015344788996178) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 981902372551442460) (lf 12416606357) (lf 12416606357)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 8117513223126915891208) (lf 3260675) (lf 3260675))) (node (node (lf 15944596496389) (lf 136352529055828) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564855) (lf 927837185984954414) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 909832139229970470) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 7305739396888977145876) (lf 3440955) (lf 3440955))) (node (node (lf 221199) (lf 9150368766067990708240) (lf 221199) (lf 221199)) (node (lf 14765605060) (lf 1008919572671791182) (lf 14765605060) (lf 14765605060)) (node (lf 140753663541480) (lf 1098986074036666436) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309923) (lf 7748524313849688014884) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617368583) (lf 1116976278525206552) (lf 891820483728162884) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 8265069170114444247064) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 67626072694859) (lf 105012488142856) (lf 67626072694859) (lf 67626072694859)) (node (lf 138004951548122) (lf 6789068426640514777096) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 5301723147) (lf 113262784528442) (lf 5301723147) (lf 5301723147)) (node (lf 2007189) (lf 963865989043896366) (lf 2007189) (lf 2007189)) (node (lf 1892515) (lf 1044916484390510612) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 6567779557548658819084) (lf 3326221) (lf 3326221))) (node (node (lf 10268893319) (lf 123156242071648) (lf 10268893319) (lf 10268893319)) (node (lf 1459221259480481796) (lf 1116992771199549494) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 945860936517435434) (lf 7449960491) (lf 7449960491)) (node (lf 3162439) (lf 909808493958610964) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 1008885487811166224) (lf 1826959) (lf 1826959)) (node (lf 1071978770998050958) (lf 981902372551442516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 122608834936902) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 8560235096289913225252) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1188959098322862084) (lf 123156241842204) (lf 8560280149878373056580) (lf 1188959098322862084)) (node (lf 3154468903) (lf 1080947481775046680) (lf 3154468903) (lf 3154468903)) (node (lf 68725987057755) (lf 860288693293219852) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 747672310303211528) (lf 2105591) (lf 2105591))) (node (node (lf 44531361882121) (lf 119859854393408) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 136350717116474) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 1004410480049553444) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 891789697402585100) (lf 3440927) (lf 3440927))) (node (node (lf 10330428900450345582600) (lf 8264825971336519286800) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15503909063) (lf 8855446061760190873654) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 882810542673657912) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 7305658340891777351716) (lf 3293521) (lf 3293521))) (node (node (lf 303139) (lf 8265105194513416765456) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 981902374833176662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 115455096930384) (lf 2023543) (lf 2023543)) (node (lf 3383707) (lf 8117450189224807006246) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 13086916643) (lf 945847186716491814) (lf 286725)) (node (lf 1368227) (lf 8855419019271705673744) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 8855446081551400173658) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 127550328922192) (lf 7986896951) (lf 7986896951))) (node (node (lf 11342520455) (lf 95668786282531) (lf 990900775847329862) (lf 11342520455)) (node (lf 96218744414351) (lf 11274977308) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057749) (lf 891789698409218060) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 7231925392399170682888) (lf 2056431) (lf 2056431))) (node (node (lf 79724190736521) (lf 136350381572160) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 123156577386560) (lf 1515577) (lf 1515577)) (node (lf 16443547813) (lf 909817291058266148) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 1044912086343876620) (lf 3227941) (lf 3227941))) (node (node (lf 10268876937) (lf 783705503086903312) (lf 10268876937) (lf 10268876937)) (node (lf 15637995717) (lf 131948912050234) (lf 15637995717) (lf 15637995717)) (node (lf 7449960527) (lf 945860937456959544) (lf 7449960527) (lf 7449960527)) (node (lf 3293523) (lf 7231889378995314442276) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 927831143100301328) (lf 882803388868755506) (lf 1597587)) (node (lf 10847144907794593103878) (lf 83571205439512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135043605) (lf 860264503768612872) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1099000918718709842) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2885902347) (lf 136350717116451) (lf 9003056054142271029322) (lf 2885902347)) (node (lf 1466419) (lf 136347495432220) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 738671709124853780) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 882780301003620360) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013707411) (lf 113262784905294) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424628641944) (lf 1117015864165466208) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15503777959) (lf 1098968476817285156) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 738671709997269012) (lf 3162419) (lf 3162419))) (node (node (lf 18143888187405) (lf 1008898685172187152) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328519691862294538) (lf 981902372551442496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 945863686705791044) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 828752498637864996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 107212584484888) (lf 909828285167910968) (lf 13221568645)) (node (lf 128104447402149) (lf 83567179153432) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761433) (lf 909801897895477256) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 5460866824533992112136) (lf 16712016057) (lf 16712016057))) (node (node (lf 1206980094170578948) (lf 107214598045750) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12013838485) (lf 1080987063388209180) (lf 12013838485) (lf 12013838485)) (node (lf 942187) (lf 909808494965243924) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1044909887589253128) (lf 3350935) (lf 3350935))) (node (node (lf 10182981046450943836164) (lf 1117010368419266646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 1080959575597252654) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 1004423674323501094) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 8560117993903508357140) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 14765555852) (lf 8265105228598277226574) (lf 14765555852) (lf 14765555852)) (node (lf 7986896947) (lf 1004413780866187334) (lf 7986896947) (lf 7986896947)) (node (lf 3309929) (lf 909817290051633188) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 107214597963804) (lf 909834882237677636) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 1116976278525345816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439131) (lf 1099000913752653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 666607518889443336) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892722831) (lf 119857706909754) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 100066832891958) (lf 31339772796951) (lf 31339772796951)) (node (lf 1597603) (lf 1098983322371915796) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 8560027917512914272268) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 136352529088632) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 100063880151094) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 93465736896554) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 1044916484390387732) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 7896134284241535614992) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 1080983764853276756) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159701) (lf 945866978798223434) (lf 66528306159701) (lf 66528306159701)) (node (lf 3449251) (lf 9003001990056021557284) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 878285499884830736) (lf 7231952432688632627242) (lf 155659)) (node (lf 160531180961796) (lf 9150593946049359642640) (lf 160531180961796) (lf 160531180961796)) (node (lf 1089988771729391762) (lf 9150666047623862812768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 14966161488) (lf 16712130791) (lf 16712130791))) (node (node (lf 92919001391241) (lf 13087604794) (lf 8560280150977884684358) (lf 92919001391241)) (node (lf 855780147877691534) (lf 11275304988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12839492374438441861204) (lf 76972189941772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 7305739390291907379208) (lf 1958111) (lf 1958111))) (node (node (lf 79724123619464) (lf 113255335444515) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023577) (lf 113260972638286) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449944167) (lf 122606553006116) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 8560280119092047478796) (lf 3162407) (lf 3162407))) (node (node (lf 6789122479188201341064) (lf 963849490866077712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15637995657) (lf 131948912214074) (lf 15637995657) (lf 15637995657)) (node (lf 110620845065368920025317422) (lf 1044957721445335096) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408215) (lf 8560054952304818077732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 963859940119330832) (lf 990889780731052082) (lf 1409359877)) (node (lf 127005338443943) (lf 92369177968664) (lf 127005338443943) (lf 127005338443943)) (node (lf 65426781003847) (lf 1004384089891045384) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 120953527591004) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476770955) (lf 95668450885678) (lf 1098993765584617552) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 113258019799068) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695200) (lf 860280997248581652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 909801896888844296) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 119857706909780) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 136350717149304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1621357445551800420) (lf 860285396503117862) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326259) (lf 7748380189865518874644) (lf 3326259) (lf 3326259))) (node (node (lf 10478164982626875817996) (lf 6715398548333900709904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15772377291) (lf 1117015860944044096) (lf 15772377291) (lf 15772377291)) (node (lf 8657969261) (lf 1004423676336767044) (lf 8657969261) (lf 8657969261)) (node (lf 3490145) (lf 7748515306650433257508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 107212584779800) (lf 101162318168120) (lf 13221666949)) (node (lf 101716168319113) (lf 1008889885857677336) (lf 101716168319113) (lf 101716168319113)) (node (lf 16711950489) (lf 945830694914506760) (lf 16711950489) (lf 16711950489)) (node (lf 8389615707) (lf 7305541231908302716936) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940485) (lf 107214598209590) (lf 9731940485) (lf 9731940485)) (node (lf 1515669) (lf 131949717749788) (lf 1515669) (lf 1515669)) (node (lf 1925349) (lf 122605479264276) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 95665833803822) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 1098983323579875366) (lf 16712016041) (lf 16712016041)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 1008885487811117072) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 8265123242996786741326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1004418178912763974) (lf 16577896691) (lf 16577896691)) (node (lf 3244397) (lf 9002920925262728740900) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 113262784528412) (lf 990899676335702084) (lf 13355835527)) (node (lf 1053937981793255562) (lf 8265123213309972791320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675210) (lf 860277698176778252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 7305649318299359805448) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 131954482479162) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 963870387090407478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852597349) (lf 860280998322323492) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 7231952416195958210572) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 6715299469142098378768) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511682) (lf 1008906378532257846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 1004411580500721714) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293515) (lf 9002956945263654748180) (lf 3293515) (lf 3293515))) (node (node (lf 4362346513) (lf 927820696397660176) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 123153624596564) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329300565) (lf 1044946171204460618) (lf 68727329300565) (lf 68727329300565)) (node (lf 3219847) (lf 7231889380094826070054) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 783715955024183312) (lf 882798990822244394) (lf 1204357)) (node (lf 1384613) (lf 1116971880747565072) (lf 1384613) (lf 1384613)) (node (lf 64327672045651) (lf 105014367084580) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 6198790635083801870468) (lf 113262785265742) (lf 1044946171204337738) (lf 6198790635083801870468)) (node (lf 8781505959233624260750) (lf 100059853537308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 1044912086343999500) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8117396129536604045320) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 963883583041880142) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 123156577386580) (lf 16711622839) (lf 16711622839)) (node (lf 7449927751) (lf 990896932388569124) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 6272631656766815633428) (lf 3326247) (lf 3326247))) (node (node (lf 3959644179) (lf 1116971880478375952) (lf 3959644179) (lf 3959644179)) (node (lf 1908873) (lf 1080977167783411776) (lf 1908873) (lf 1908873)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 801730898994544676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1008913528579162128) (lf 7305793459875714990136) (lf 2483134469)) (node (lf 127005875364007) (lf 783709902341521432) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248573974) (lf 860278797419986952) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 127556167499880) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476885643) (lf 1080959575597105187) (lf 127550597431376) (lf 11476885643)) (node (lf 133602945163411) (lf 131948912214044) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101304993) (lf 828743699524943892) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 1044909887320621064) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 123158389325908) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 95661807058990) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 882810541465698342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 765693305882492948) (lf 3277113) (lf 3277113))) (node (node (lf 270351) (lf 7895990169053459496976) (lf 270351) (lf 270351)) (node (lf 13624713357) (lf 136347764326464) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541480) (lf 107764958199876) (lf 140753663541480) (lf 140753663541480)) (node (lf 3195235) (lf 9002893903664964468772) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 1080953530968047640) (lf 9002956965054864048184) (lf 1543577607)) (node (lf 828755251310133384) (lf 927825091759816728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 8559919828922833928200) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973575) (lf 107214598537270) (lf 1140973575) (lf 1140973575)) (node (lf 16443187349) (lf 95668786429998) (lf 16443187349) (lf 16443187349)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 9002677717688710758412) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 1080987068958376032) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 9150666020136072118318) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 882810541734133802) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 9002893894868871446548) (lf 3260741) (lf 3260741))) (node (node (lf 1564823) (lf 79170474868752) (lf 1564823) (lf 1564823)) (node (lf 131405532684431) (lf 1008919574550937678) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1044957722384859206) (lf 16577880275) (lf 16577880275)) (node (lf 3211631) (lf 90167201890340) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1122313) (lf 117660831105052) (lf 8117513256112264724548) (lf 1122313)) (node (lf 1351821) (lf 9150593950447406153752) (lf 1351821) (lf 1351821)) (node (lf 9224371956382669815962) (lf 1004393985764278284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 738665112927502344) (lf 974943) (lf 974943))) (node (node (lf 1140973577) (lf 113262784528448) (lf 1140973577) (lf 1140973577)) (node (lf 100617327796375) (lf 100066833432630) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 860288694903832612) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 7748515293456293724172) (lf 3522845) (lf 3522845))) (node (node (lf 10330320810210796666888) (lf 684626313834856464) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14430101703) (lf 8043744286519220420662) (lf 14430101703) (lf 14430101703)) (node (lf 1639378441600868458) (lf 1044957721042681906) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 1098959680724369428) (lf 3178833) (lf 3178833))) (node (node (lf 15100813465) (lf 1080943082922999824) (lf 15100813465) (lf 15100813465)) (node (lf 63227757764691) (lf 8265123247394833252438) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 122609103372362) (lf 16712114419) (lf 16712114419)) (node (lf 3506557) (lf 7305793449980110340134) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 89619861815312) (lf 1044928579018293290) (lf 1204359)) (node (lf 1876133) (lf 981868287690506264) (lf 1876133) (lf 1876133)) (node (lf 64327135158293) (lf 122610311200831) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 115455969452114) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 131952670539811) (lf 9002956974950468698186) (lf 2885787659)) (node (lf 7583834129) (lf 113254932676636) (lf 7583834129) (lf 7583834129)) (node (lf 778319) (lf 122604942622732) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 7453367386077380771848) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570256915) (lf 1080977171206242382) (lf 5570256915) (lf 5570256915)) (node (lf 12416524441) (lf 1008923975550238806) (lf 12416524441) (lf 12416524441)) (node (lf 16577798375) (lf 105014367191076) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 738671708118220820) (lf 3326251) (lf 3326251))) (node (node (lf 14698111115) (lf 92368640884752) (lf 14698111115) (lf 14698111115)) (node (lf 58829979607051) (lf 123151745450048) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911023) (lf 107757508788287) (lf 16040911023) (lf 16040911023)) (node (lf 3539291) (lf 828752496758816804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 79173158985744) (lf 8560172056890246201400) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 819738700702728216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843415) (lf 882810539452432392) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 1099005860212703327) (lf 16712114409) (lf 16712114409))) (node (node (lf 1155085) (lf 107214061666350) (lf 1044956067077619804) (lf 1155085)) (node (lf 16443187379) (lf 1008923970718318620) (lf 16443187379) (lf 16443187379)) (node (lf 942181) (lf 891817739512496148) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 9002956938666584981512) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 13087244372) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 95663149285422) (lf 1564847) (lf 1564847)) (node (lf 15638257833) (lf 1004413778718703654) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 7453313349478921994260) (lf 3506491) (lf 3506491))) (node (node (lf 778267) (lf 783705508321542160) (lf 778267) (lf 778267)) (node (lf 120959836651660) (lf 1080977167783460942) (lf 120959836651660) (lf 120959836651660)) (node (lf 17181843688) (lf 1098986069003329604) (lf 17181843688) (lf 17181843688)) (node (lf 3342691) (lf 8117459195324550135844) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764852231) (lf 1116999920173121560) (lf 7748524331441874059332) (lf 4764852231)) (node (lf 1044936279962468488) (lf 8855364980474223640600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033349713947) (lf 74774039224328) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 7231790284410349322248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301723143) (lf 10939433018) (lf 5301723143) (lf 5301723143)) (node (lf 16443023509) (lf 1008901985317683246) (lf 16443023509) (lf 16443023509)) (node (lf 1990891) (lf 1044957719029415956) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 6789140486433576091660) (lf 3178773) (lf 3178773))) (node (node (lf 12282175639) (lf 123158389555296) (lf 12282175639) (lf 12282175639)) (node (lf 11953940565910645915652) (lf 927841584031465526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1004423674591936554) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 7748542319452104507412) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627507527822) (lf 1080943082922835984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 1008923970718318676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1098987168514957382) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 945846088949710884) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188963496369373188) (lf 123158389325852) (lf 990899677409542212) (lf 1188963496369373188)) (node (lf 3154468879) (lf 1116976278794076184) (lf 3154468879) (lf 3154468879)) (node (lf 53332555816989) (lf 882810539720867852) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 6789167505832317108232) (lf 2105583) (lf 2105583))) (node (node (lf 5435957261) (lf 123156241842240) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 113260972589120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 891817740586237988) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8560199054298754662412) (lf 3490079) (lf 3490079))) (node (node (lf 10268893333) (lf 8855121781696298680336) (lf 10268893333) (lf 10268893333)) (node (lf 14430036103) (lf 9150593966940080570422) (lf 14430036103) (lf 14430036103)) (node (lf 7584211051) (lf 1004410481391730744) (lf 7584211051) (lf 7584211051)) (node (lf 3342673) (lf 747687703466000420) (lf 3342673) (lf 3342673))) (node (node (lf 319523) (lf 8855401004873196158992) (lf 319523) (lf 319523)) (node (lf 102157552558725185994768402) (lf 8855446079352376918102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147507) (lf 122609640030288) (lf 8121147507) (lf 8121147507)) (node (lf 3408255) (lf 8560172046994641551398) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p27840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118624d8460886b127421a4437893a10da1e8c49f07a10e8e1a583a2874f0d2c1d343a186960e82201c34d080546f624c84ae895b126425651bb83e646ea8cac2452329460e1039182a33708248cd518d86aa46328abc1f122ad45162ef9144a2070d1c881519989f20852898c349226116fe19f85be85230cfc1484297867e0a5a1f0c4a707c111be251846e87670d4c1d943db894e0f6a1ecc4a707b10f7e25383de85ff0cf417f4303867a0c0a182c33d0609102e1aa840a847f081c11f423b840e08ea120c2070481104e1aa8412881b0d542064239840e08e221ec4a508790bf619e82fc86030cf418042b984160ae2137c20904dd10461aa8410a1a316548684477894611da239c4a308e511c6251847088eb128c23a44b9894212e21c1c35107050c7618e91bca3030d548c044e789ce4662886c33d22190bd610382f4a3b31f6c2f951d782f247563d686e98fce1ba2149c239047e148c14951d3851e03b407280968df71bec0e151d1807a0d7a8e7c11d233d473639a87938f621e4a399c7e70e65472e2f991c986be1d643ef51c78236467a8e2c6e30fbd470e03691c104790e0e03985270705470607680e900510d7e1a3835ea37f136c011823ca37b0cf4308815f060146ee24c86ab095d46e63558489027e469c89c91b69ff746bc2da440f86aa103a797d1b91e5e109c7fd51b9883e106c79651b783ca46d60c981aca0ef107c83b51b383ce1ecc0d686f78e9e1bda8d8c19b0cae0fd423044b3893212ca8d7c5930b2213a28d6c1e7091246ae24c86a3095e18a48d4c7ad0fcb1f9c3f251a78932079c24484aea34b4694516830b14554696187830d15d1468e2908550a34304543a850bd9ee2420420e90bca33f0d1c01e814522ba0d7a207c5df081d46468c88a34a33b33a4713841d1b81103e099840ea3370d4c2b484e8a333136c011823ea32f07140e7818ea32b01140348096a327156c04f84cb04ce1efc38fc7430e3d4646585830915e9463e0e681d9031d46360948410a317006c0118096a313010c0a69187803e025a8c2c4a50942114a8c1c069047d460625184a5081545fe29285230d290ab610182aca2fb0a745a4517b86aa04a4207517986aa103a8bbc51300b614c403f91758f8e1b463d386d0a2e7419483583cb20e945c6103852104750a5619f8294a2df13c4298516d9336268414d89a8a2d70a448b4c59f0b3613a21adc34706b5459e278835ea2cb03fc0828e4aa2c71a6c334516180720d8627b8360a2bf13dc2ad83470402027c01c82690e320d823acc7a70eb11b8e3d386e2a2bb1d6c372c7430dc93af675e8ec508363a928adc4d709b21972869c52721a5456634f8342a2af126435383e9096145561a384f706b9454e01890cca2a3027c890514fa1d21c0a8a6c5b11d411b7e08a86dea2970d4425384a507051c9e0558266822b1fb4393410f822a07240875149a29213f427c9084a2933ed427a8fb6a28f451c83984fb2175451e27a84f720e94516099841285d70ce4175514380660d7403d91418d961d4a89fc033005a3bd289ec03306b901be1a8806f01e20e0a15bc02921aa0adc180513b8396076c08651398f561bc63fa86f0847b081c11e50d3840e434a1eec4a701e20f7289bc74b0f5f1ec43d75135809243ac0145133884e046c0a351318a36018c1ba512fa19a44b603e912b8e0a1b2e3f786caa253165c2dd512782de01fa892c7cf0e0d448e3328578a24300b407e80c2a23f1adc3a8511d8aea446e26587cb0fda1ed288cc665084a17d2108c1fd042108560fe8214a22f16a488ac5590ae9444e2ad8574a2230d742bc910f8eaa1f3e3f087cea21316ac2974719a2121c6235fc6bf0fba17d2886c61b02d60c02885c0fb01851d9e3b391098fda1d4210ac0370429441e2d58574a20b1d9c3f68702842700e410084ff0425440e27d803d084e0d82880c41f023a051a87fc4fd042943f60f381c3095e1be43fe87a8a1f71c24370c7d90dc143e623181c30f321fd437d46338c6618ec34a50f78352032287ac6eb0f621fa2321c5950b7518de0e481c7052a1a2418145bf8b2e0a522bdc33902aa1814176862f0e621ff43f145778c6e190c34a42f58a42092c17a8071047d12f62bd84bd0aed16e62dc867f0b7d43ce260852ea1df001c00290eea1d7049409181de8e1f43ac38743dd8b420f72878c33f05251ca600480030e5143be2e282ac8e2f129c1ee46c78d8e1c5a3b1c7a70ec51d763f687668d6f1adc3ae50ed800e000428a8226a1d71fb43e04f898ab615647c450e98fda1c62873c75f0ed1439600380030ab6099a80ac55b0ab240523c2c6bf0f09438e00480010f87144c1b946b98d721f0a395c6bf0e551d7e35c875e8e5315641d247118e221fbc39450e18d861c7286fc031005a3b9286ec7670fda1f2a3b7c7ef0e210a3e19f828e8d871b0c3b750db8e221fbc38d50d98fda1c3a86bc69d0d4e15c20b4c5150a6105960b28169005143560b381630051056e0ae815b0051434e039823ea1a3128c1d483dca19f1ce43fe87f0a0b716cc2d8905aa19b07f410948bd90322414412829d1165206640c88bd053220ea4d8c29b053e26c240cc29b053e2062865c06d00e2077a864c29b053e26f2723d0c71c8e00b40188eca9c8f431c72d80371c8d431e017803500763922862c1f30685) (ReplayFast.packedGroup 6 0x51a296c7050d721c1c3e784f30b5614b287dc14521f61e72296c575098214b2966c5132597016c1ba52c98076051487d90cca58f144c8b752c5887245ea69bc3931a6d4b0e86685f325831f6438452bf867a0cfc95ec06904714aee19b86510f754ae639887449e6b00fc01d8f348bbb082410382908bb317742ec466b8ca219aa95bc2b5026a174c17052578052470492b52b58076083a959c1e3035d4ac6878829504da08bc27452af8cfa1a242db40b5816a02b41e052ad80fe4aae89590cca55345041ad52a786ce14a41cc51a58d3a4692952c1932547194419752a18c160564176529f891606ba94ec1570c0610d294dc7330e794a663868700a52f122c58e529589fe0d7a949d0d500520ac41805135815e082489a5291890a120c5f75281861a4a02947c30d02aa181417652778326194493b528d83ce12242f691aaa5170cdc32885830f754a260b5843c944f11f4513528783da05ea942c6030c554a060aa9280a50704c409681dea5031a8c90cc1ed243149fe327848122c549f633d85ba97b30f945cc49ed93da303c50983e517b127b64f683e907ce2f524f6ca0f07c627b293dc5a101e20f7a93cc73b0e8d490e921835ca4ef1ce4198527581da08d414a527380b208a2934c5a124d149c614781d50609497692e81aca4df121c0f691a5a37a469433451b18d3a46c2936d1c1052949ae1aa835308e149a60788294a4cf0ec40cf8474a4c70ea4931526582b2182c8b352638cf619fc23a926183a21c5a92fc67d0cfe493a8fed1fd035d497637a873ea3ff064c32891ff035d496e37486f8a4b347f4334525784d643c2929c33124a6118a92ac3370e721b14197814f054e0c02929c7430e7d49460e88474a49b08ac148828f0d124932927c22b052a49360ea8302a4971b8c38e51dd81e24772924c03906ba491e06186dd0eb54916360871ca48714c4920c6b90ea548fe1bb83d8a47b46948de523b86f60f6a0bec1e7027e05f48d352398de206ba91bc6f50e951af6906835e82a71ac4894415182a60544156872b0d7948d6131921ea3ab05540bd417da3aa05f2919c6dd0fa948c630986948bb3176434a522f8a6248b635c8704a45717143da52298e96489e3d784b2a44b064c0d7522383c607d4910c48b0d3a12c290fc1930ca20cc290ec7dd0e8d486e3de8791086d47ae06a81bd23d5486625991d502f5485e35c87cca42b01dc110825aa42713fc908c03f241f0d64866920d8e1a1d6a905c1d5031d478e1a191e302f5482686a8302a40f04fc0bc40cf819e162e065802883eb19440c9833709161a740f384990f521eac39c86f10fba0cc419781ad035e19ac33490ff013e156c2e2811b0aea1f2c87481150f6a099c15686090b161eea047c08f03ea042a902c15f0601480e2a685b8a4030ecc1e051ff8cd647f637b87f8a3f7098c13c51f982be0c0a8fbc069047946c68d884b0a3eb148411e43cf8b060f3a8f9c64f08c547c68928578a3df0ea41ee51ed827e06b28f5c33104c643c28f4c0e70221479e07290f0a3cb44dc25851e38dd61d2a8f0c1950c9e0fd423051df8b2e43c28eec5a121e1476e3c28756a3b31e048ec51c38c9e11828d8c66b234b1f743d551938eb21bfa8c8c71f0e0145ae032806703bd459e0e187bea2b316541ef5143803a025a89ec4fb239544ce2ca85b4a25f1a74891c48b237944662cb8290a2231d043d950ff8cd213d433550fd8402464a15bc33d056d43de24c90fca18b0d1c8884293840e0a4a402c33f22d5200e1a39142900300c489747ff840e470a257c6a3095d1ff601a90f68ff713d488c47f589ea448a2bdc30d0af51fce24d91b08fdf00cc8b347eda34a46423f3c33522b10d861a383608fc30d1c89e47278abe1c9a31bc1cb0c6d1f0e1a487c28f6300ec87f47a7807a44ca3cec4f321990aae10182aa841f07f4107426584020992134c20104d1099e100826689631264258436f86920dba1bac34906e90bb619c82ec845307fc114422583fe0892113c1ff044d088e0ff8222874b0d2c1d242ef86720bba196c33706590abe10182ae8e9f0cd48624343866a0d0a1aec34706b90d661a3835888030d34200437186920dc21b9c34906e50ff61a683fc87ff0d341ff44638936118a1e7c49f079d1bf63a786fc8e9b1d3c3a647418e9e1d02376c74f0dd9070e3d881c28deb1ec437a47758f621dd23a1c7b10f391bae3d886ea80231d0c00847258e861c92386c7430e191b763a186dc8da71d0c369472f8e861cba360c7a70d811df63d3877c8db71e9c36d47878f4e1e1a3c5c7e70f151e463f387908fbb1fd43f947998fea1e623c4c7f50f111cee3fa873a8f771ff43dd46c58ffa1b123cbc7fd0f2d1e363fe878c8ee71ff43b947398ffa1ce2398c7fd0e611f663ec87dc8f4b1f643d247378fb21cda3d1c7e10f451dee3f0877a8ed71f843b547218fc21c8236bc7e10dad163e3f7858e8ef31fbc3bc47b58fda1ed235ac7ed0d691e063f687808cf3201433c47d78ffe19e23dfc8030cf11ef640086788f771fec33c458f8fae163a265c7bb09951ee63dc84ca8f6f1edc26547b58f6a132a380c7bf09951bfe3de84ca83871bfc0e146fd8e02070a37cc6fd03851b1637c81c280231b1400846c18d82004235ec6bd00211aee35d80108d6b1ad4008432f866e0cba198c3370661)) (q (ReplayFast.packedGroup 6 0x30ae055855f07960e923e1c10b000e13cc1088007006e00fc08587070f9e30ac3e18c3d193530ae003810b09e636dc883855b0ab24c6a3e1c7050d721c0c35b810b000e069c0188c4309e60edc88481a70216001c0188c430002352c6ec8e0b1be60f2c1b9410b800e30ac71b84f90216084438387cf191615d2085c55b0ab235849768dec800f30ac0d3810b000e1f0c68d8c95262200b462b47c398ba069c3e1931118f2156c2ac932698f3069c3e1931118ba352c67f92171a151f0e003810b0f8630c40168c6e987b4b542ad855918f11f0e00382171879001e13b800680130f2c39490e721c5001e003810b000230ac0d38d4b1a3633fc9928cf90f8609d4677400798ba042c0018c2b034e352c19e833f00d24c441208d1b19fe14340038cf9076e342c682855907964c1c1d2876b0f89001e0d3931118ba30ac68d85ab09da0cf419f80690482143426c8d4b19fe042c0048001000e00f4652852f0f821f1c35c86b70eb20dd41ac842d22f634441fb84150f6e345c2ac8ccb8772341262ec10b1a3e069c9888ccb18b9360e6c18033005a31fa6c1cc3f0072309a62ecc9b005a3172665c0031856069c6a58ccb076e382c6f98e371bb20f2c87187610ed60e942af82731ac9332e0d393111995042e0858d83042e347a6c1c10b042e30ac7028d83034e352c68d8cff19f20edc6858d050ab2485a702c10b042e45b2645c5b11c0931e663c92ed19154c3e289930789da442297bc5130a5d45b668f916d04f11b5636a87d2a2db30ac68d85ab1856346c0d38d4b19fe4bb4682855909da144c8b6521789da144c2d4916d8a5e485c2ba46d58db64bca085c33f034e0cf411d84d7047200741378d8322da33bc0298c2b1a36352c67f8cf9257e1f0c618869103b61a0c0e59319021616dc36a47c3876e342c6828d1f0ab20f2c05587c325c3439c1d2516d84ee30f60d392bf1856076c0e5810b03ae1a44341833d0d1a16dc16d82d9059a063c32487ed18fa30f407d86d5867e45b2365c6d50d9601f26c1c3571856069c6c19311261e346c1ae87530d724c44983512b853a0a7c51b4d83834e0d5c665cc2b1a960e62615c1a7067a0cfc8b882470a420934125824100a64cac6158c3119ee3294970817500fe1b4c3ad839119f2440c9904c2ba656069c19e833f22e209341238c2b199613fc1078d83072232ea6c1c1a726560cf419f91711996360c27c8247049a30ac290824100a61c2c62e86d125ed360e19e833f22e2092c1268c3d1b0644ac95a4ccb867a069c19f9171048e09349958c2b19964332615c03b25c230aa665d32b034e0cf419f9171049a1c2c3ac8ccb185600ec1ae932c9997069c995870b0da2360c19e833f22e2091c97085210482014c6a592ff262a04146654d83867a0cfc8b8824725c2148412080530496360c03e532d872230fa995c33d034e0cfc8b8824d048e4cac99884fd07224cbc9968c3ea65f4cc40188391265613f40d3833d067e14841208053219a1c2c368875900fa1f849975331a656069c19e833f0a4209040299171049a091c998839119f14cc69988c30a6671994862533189f64c941ae875b0da601f40828d0aa6570e4499582dd1b794cbe0828da0a6574cac27f833d034e0cfc8b88247049a4cb699292d0a6570cf40d3833f22e2091c994c2dd1a494c9e67792ed1a094c9601f803318614c8e1708d338a0234ca990c33d067e45c412682471a9633fc6188ca51a4a00cc0ba850126021b3c370931f028a10746998d10a63f046c08e8cf31a56344298ec09f01424c6e6ab92ed1b314c6607d8c6ea62f00cc1af914100f9360e0828d828e331c641ae52fd805a4bf298ac07d0102016c0ba8cbea627016c97e5311848a4afa987d30f09e613c467c530f9b6213fc68d530d867a049c15c530ba1ea05e2984c29f053a2cfa983cd4b19fe144c29785b31a154c163ec85f2a607119420551c7884e471a97dc03f25f64332980c05b00fd4bfe01d817525594bf607d807ca5f71c1435c92c6a5f3016c97bc17500fd4bd6057826ea5e7027c0614c439a960cf419f850d0a2609040348c42a5e31c2c977c7590fc14bb619f92eb8ad202ec13752e98f261efa973c0310f394b0696087faa5cb156c3da52e38abe0e92970c031005e3292913d2270e6948be279922f0f394b7e24f80e1038543ee4b7830b12e5352e19e833f19d7149c0398240986f00ec0ba90fa834f069c6758d4b09f230da96ec70d21994b6e381870b0e0e1d7436d87cf074a030c1f38574a5b313fc96bc03f25a10dbe289836ea38b16a42ba4d4f8156157c1d34d418e16433269ec75906bd34de39a86eb02f134ce31f8d2f8ba617ea695c33d18eb04cc2ef82b8986f069c67582110e0e1f3c63a8c36995702fc8fd4c758ab634f46954c378aea16c46a04c1b97660c345b2432b82ea45da0d3c277042e075c0ed81cb18ea0b646558035059a34cc16082db04e234bc6a78d4b1a5613d40d382e91a6e30dc085818f01f605d44b542e98b8a046c17482ad0e5a045437187db028a0c3c2f942e986160c248e241a798ea306c199833d067e2a140d181a715f22ba456b8b0d06560b9c174828104fe198c8b351c5828a47142f94d37884e34da96ac4ed220d4b4e04f80c69a7b0cfc2a9855904de02ec69e52d1a19a1c2c3ac835ca39b473495052cf8352) (ReplayFast.packedGroup 6 0x288624c84870bda12bc8d4862a943f287c5138a2086330c641814d1186b2342e920852e99cf018c1134cd58142156496d46d98dc21b623c3c7870e5933462768c8b198b48b48664cbf82de114a65dc0fd019132e6137827899670284061411f869a047c04e86b4994302846504caf8a26016c1b94ca18ab20e92642c2f1047d31a628a9272984f144c2984b4f8c364a2259cc03700623932599c46523192a4e01f9294897f1a94132c343145618aa111c1d70fbe001c1118d6d18fe32ec13a803b0236355c132827d04490ca627e85c5219a0ab4154c1150e0508961548703219a12fc25d82ad0e220892154d0d9022a345a132c1d704ca31fc3ef8d6d000e0b946be82a906520b446de4329800e09d46ab81ff084a36ac3d8870321d21c9c1dc8d988553001c63f82751a15099663f8b330fbe35b40038c7f04ca0b946be82751aae046c0ff833f16722cfc16882a91b7a1ec46db8a93169e1c0c0f28665022a0ca2599c27506670ccc6ab426584ea355c003833d067e09f4599422383ae1f7c003803f09fe088c63d8c690236099463e82e5219a1c0c86c8115055a130c114805900c6309c1c68c8484cb484c21382d11941088e00382210d221a0c19f82752426088c6598d53083a109c6b88d7b05a24c8c6bc8d750b6e3492111d213195e099411184230842105466d8ce71a663342631d1f12199088e9098caf04ca088c20e842718c638cc7148d331c29318e213811b195e13fc01f8347000e07fc8668703022a32e471e82e11b86318c02c86b501560ee46fc4cb9800e088419e833f05a209f465c8d8d04b20b945694cb9884e107408d80070a024c8c7128d870bf60b942e082ac8447336c66a822319ce001c662851b071632fa111c4ff007e001c16890cd1972338438182e50ab609f487490d90446099a132c0070a2a347c6888cd504ca32e466282d119cd331627f803f068e001c0ff85c5219a1c0c3da855f07723312132c0070a2a13fc01f82e5219a1c0c86c81150452003415685c504c93446003851509fe00fc2108ce705a232e417290cd0e0643646884d1f884e099627f803f219a1c0c86c90e90e1a0d1c003851503fe347c69e82d11c86156c13e870104ca0aa41124d3d8d221a0c29485b7000e088419f8d911a4b096413e85ab15c1347e00382e51a2309f41124caf84ea001c11086910d060cf4657841d084e35746b482d1264635546b08d650b6e096417285ab15e50ca615682af05ca0ca40d792370fcd33be0908cee99ff13fc01f90cc99df17342014ca5a5be1efa637c29d044d305e27f803f06b928ae3a687ea8e5f45bc3e3875906b11c7e3978700866709f400341d78fbe33e40eb8cf719e628ac16782d1194a34942e284fb007a0d1c6378c17000e09d468f8cef0ab609f468887fb06661d6c1af43338236001c19986e50e3e1cbc02e8147028a0994156819303c2055467f4d11807a472267fc6c50dde06ba02ec1ff014601740084a2b859e0b4465284271a49075e63781d71456344420e841b26523292515ccf3000e0b941838221067a0cfc67f932304ea28aa67fc307000e088419e833f009204a40a6827519de09f40c3825715a5332e26784df0bf530c62ad8578945733bc12c827d15a5075e0eb84f71a3d1b7e08d803d028a1b7c15641d799e6001c1728c6f067a075c6528a2b02de2d8418782dd19e6001c17280491a4a17142f987db029a045408b82ac9457329400382e5199600140068a2b18620d7c8a0807e9997329467f9329000e0b942e28cca99ff001c172932514570cf40c38a3e83af33cc63780d118de00f408d800705ca075c020919f145633fa695c6c70eb533fe0b78307000e088404b839704b128ae029806b19fe146c1148d3d0e29075e0038137060e08840eb81cb067a30c40c7825702ea28aa68bc22509860ab2665c2ad1a7a1cb23efcda705821f7c1628d248fbf369c1608cf921ce31bc3ef930d194a00f419e82b9022e34ac688841b0b8644242f991030eb61b940a282bb1be633da3efcd1f0fbe4c7c66547df8fbe332e1618ca48fbf34ac688841b0b8637643ef85f5026e137c6a58cef056a138c10580070442075c0e5833f0cca345c15d8cf704fa033466580411862063c12b81751451332e0038d4b19de09f401e834703fe00a40298ccb0156491439345f18fb617c2884cdd90fbd441e86c8226a20305d48cf50e7a1ce13ec27a8db6a1cf369c87384f71c8613dc1648d1ea1cf33e41648dbc9b4f369c27f84f91b6d369e96b8da69c4b107431f8e249c170d7c88785749c0b016495642238016088a6f9c33d1bdb0c341878b609bb31d648814dc384aa0cf40c68647064d369e1618c7f1976369c6ab8d4b1b6e154c3e18da18b6236826d3c007007634ac6d390cd0e121f6438586e30e061e04874811d03fe09f43938d991b86107c2e191010bea100c24283b91b55370e1628dbc9ab3106c9074d4b867e4bd2685c27d1aad1fd62ad87f498bb13cc10887050d72315a3e1c211034f44942ba410b8aea4b743ea40078f86001c08584f3034e352c62e90cd1a161c1c3e792d50ab615646ac92ed1b85342e085851318ba1f0c0038d0589e643343828c9b8d724422645c51318f316a42974c5d834e352c6ec87c3000e042c27990cd0e0a1ae47058c578a2630f2621c07d22ea14ba61ec5b30a5d))) (q (q (ReplayFast.packedGroup 6 0x32640ee81cd094e382408680fd13c904ee1a78e4100f6129425186c319be050420f84250276387471691451aee0eec1c283931c76080c1da8c991c12375c62d8df10692016c05083cb0d761dac65046c39c8207740e68d691c3a105c71683bb070a0e4c64c8e09021a375c62d80fd01f20f2c1da8df081f3129425184a713ce0fd44f4405d9c8203e402e803d007e337c68e86c305a6363a22fc45f033637c48b683b91ac638ec8af8c98874b45b46b142bd82de0692052c0a500be0e94264801080bb01ec0b7805d034b187c8c2405d9c8201742e1913c80bb069472084fb06be1d5c3ec8751022a1d6c03d8c23094a125c2518e1d06aa45146bb8e330b8a1b9427d83470f4e046c2fa85f303c206542e582af055a121423081550f361e7c39987410dfa4a3c02e921e834b390427d835f0eae1f643ad86e50ea204541a3807b1846129425182bd1c3a0d548a28d77040617147148e2d1ad2337c3d3811b0be607840d282ad0f22122c2fa47918942129424b84a3094e2fdc5e78159253a037437cc7910df11db62e285f4857b390427d835f0ea21e042e18cef080635dc08e82bd0d8701ec0b786810d160c1c3249184857b337c15e8d8e898b055c0f6869d23ae46f2081c06b229501ee71d807b1b6a13dc3478681094a128c70485b502061314361876d1c3a35a42068cdf022e467a3b6ce3b00f636d427b8bc507f60fe43b68c5b143e1d441ac4a1f9c7601ec6da84f71c4a37c42ac834b094a129c3ae83a50796375c1c1806b1a92452c0ff850d0f691db671d807b1b6a13dc7128df10ab20d2c25284a700661f843a8875d074a0f2c6eb83831a9207fc02c86b48d87040c71d8e251be2129c1ce85b1177d040e71d807b1b6a13dc7128df10ab2287c5e28e1519be35a470e83f5030e316c01987e10ea21d6c3ae86d3074e002c03f40f9884e106c6fc8cde80f7040c1dd868f0d0216d470480f91c3a2f1403d83f51c4a37c40ee84a1039a129c3618bbd17d60f2c1f38dd714c627d2361c68f0d0216d470480f91c3a2f1403d83f51c4a37c450f81dd039a1b0c1e583e307ca375c53189f68d8707740e684a7177e0fa46e189e480f7040c07c8e1d00f639047128df1143e1a3c0ee86810942073425184a7098a107c66f8187070a375c70485b507962f3c5e883bb07d204344f444c5894e128c5dd84a117ca1a3c3408e090b6a473a081c0f91c3a01ec7208e3b1c4a37c42518e2d082e115c3328be881f335a466f8e251be21294251840d2302007c26c914b1bae03e452d807b1c8238ec7128df1094e328464c83bb1c5a10943328bc281f3128c252840d003e460426c914b1bae01ec7208d6919be0d3c8a28d77023617141018e3b09ea38946f8855906962f143b686c30ed61f6437f87fb06da38b41dd8c99014200d435d407b9c16178c7128df10696287c5e28c230d1e1a042508497094e0e4c62d928919be463c08e802f060e19041c28e090b6a375c218842f0796016c94a87710ed21b4c3af807b06e603d408180f9098a27b4008862d01521f9437c52959c1238946f883851bae0f2c71d85590742328422b8c99077638b2944c39318b638ec1c28dd7179213e4920c03123e34aac98046bf8d7e1d5a8e7c3e317cd47261728d7686b70d6c0a243bf817e0efa6f9cdf31c1138ce6b48cde9c4b12942518e251c3a129c71983b3004a1032719ce251c3a137c8c04e259c4a326471d83b9076e38b46da84f7082a38cc8e78cde9c67389464c83b7077238b46da84151c762aec33282dd1c812aee25084a315762fa423f8bee9c4b389466f82d91c65431627b90c49c67347401b8e3b09f245b46b18e331a831b6c6a0516d8946129c884c0bb0ad20eca719c0371c4a337c9798e3318b603f47044e33830e287a712ce251c750d6e370875706b538967198e251b6a02fc0ee81cd0726316c1da8e2d1c12043420c90e781fa2632712c035023a0d3420e8e2522c138ce0d48e2d1c531284251849494e329c45374a5b8796382252bc4a3094e296c1fa8a56943f128c2508495143d37e66b48e1c94e30f8c5384df387960e146eb4a638712043206fc4a1094e298c52b83e314c9037606e80df0d693766324845294f312942518d3c94e708cc2744a1f9c5a12842518a1f14f229bc2458a7294f311fc2428a789b4f13ec8cf4bc5978a369a5e4c2df1a392f1634786810b6a382425084a5094e2f245e28bc717fe0f9c06889fc979312942538dd91be62f246fc83e513fd29b625084a5094e296453583e314d938968ae81429c2b109c20e8e411c17357470e4df983ba07346e14df383ba12940e684a707c60fa46e189e69bb3077425084a5039a129c5e38bff07ce27f46e1c09102192f1670484a5094e2f1471683bb077238ec6da8df109ee37641f183e913ce02446e183989bb312942538bc907ca0f2c4ff8dd70122370e1c18c5b1a9201644014bc5978a129423d8be1094a129c1f18bb8978b128425284a3094e2fdc5fc83e3178936ae34786810b79369e34786810b7a129c2528a59094229ac53683e31c11361e95580809af709f41134d718252104a6b4c4a50946352a6b2c2170fd935762e991809a9704a42064d3d86aa4512637c52f18de01f2692cc89070631da336c69d0cd9347e55d8ab388fa2aca68bc4f71c15172e2e58651055d289e103820504b1) (ReplayFast.packedGroup 6 0x118c3c88a2f848a460a3c8c5150a26298c5f18459179205d41888463181a1cdc340868b0a5246143248369042e28ba1b4c5131aba373c28a8bc90d1e077434081cd0a52107420c83a506d20eec6e58c89021a24b42da87908e6f145425d850d094a128c253838322960e346988c39070a007c08d8175074a467c20e840d1a890c4628a851314c612ec86687050d721c2439b870b0eb21b445f18c0d08b2308c5e48175230a187c29a8311053e0202611c4bb07260d741d24c0d83b21a2c18085130a2a14348c7838d1a7602548c14be383b21a2c18085150a2612ec2868529026e15e42318bc502de061c5e48031219a1c2c3688be31a7601fc0298261047d2f8e8a5805300fd2f2625284a7188a0e0c61c4bc58a2614a409b857908c6461430f892d178600fc01883a5070a0e4c6224bc38a2612ec866870b0e0a1d6435c85350b522f0c1d283851b952f0e25d835c94c712942538d81070634d252dc4a5094e34924f4c2492305118e25284a708c51176320845c8a5714ac67246ff89e630f2295c05d0af232a4279814118da298c52d8ce90a5633241db83b9197a336401f93328a5715e465481fd14b60174279814118da333c531845919d227a41a587b90f9e1edc35c85a90a5615c437f8665197a0eec66c4acf8946129c05883b294c715642ad8cc922da32c252dca5b1aba334a52dc57919520504636805d0d1e1a0425184a7143e32f41dd8cd9076e332422b85b5199e16a45e883cb070a330a50fc4f325ad1bfe3dc86ff0f9e1d642b885ed06b127a625284a30b8617146698d3d1969279e0c391848feb080427692e48af30b642bc47bd9bee115c710479b8f7a2b3a2bcc14104ee31b222dc0ff25e505067148579028245b465889e719b2116c67489e90fea32f43e983930db6333c8a88c2e88b701744f38579028245b4658879b1952336405f868f03ba1a040e68d5d19a6116c65e83930b6a333c617810d0f2316a407e855c88b73574669834d0ab61164276841522c2116c3a8457993ce1e6c0a082d900ba45b46788a1f1a3215e467e855b09da343c8e287d30db645443c845798ab6027c2768347007227a46948d691a2a10548b087510eb61d543c086dd0f9e0b2c063857919ea12146774a1fa2da33c42ad84ed076a33f401c835d0eaa1f3c8e28d0e93d30d1c21087f5221e45824f3cce50f360b6469149338b8617ca496c4a5094e145428984aa8f7b303423f8c108f3705048b6820d017e09e23c8c3931869157625284a30ab91b0e09082ae8ca70f2c1fd45c9970e0a7459b41419c5205022d6c0bf03ba12940e684a31bca044407f855d93ee281c1fa89fe8a2f13b425084a51892314462680a10ab216a488b87cb0fa61d7436d8ca1074e32cc1f28beb07ea2ffa255cddd07063532231c5150a26117e67683831a0511760c4918488b70b0416d8cb519d2080c9154459894a129c28a8513195a0e0c66140f9879603f407c43cd87962eea1d2c4a5094e1454289839d9a720e0c6cb40a9882e170c8ec80a886e712942538d51070637821b6c4a5094635c21b4c4a5094e145428981999a8e0e0c6e94141817e0f0a09dc4f3042902a622b8cee814b0b2c67a407b8fca1ef202ec05d00f60b7466f407b814a36d402e807b02de1284252839308a6316c32081751b1d029605292d91a39029602e80a51c2a0502052c05d0152029401e803f1792337a054c4ff1a3a0b6c02e40a580ba357470e80a5023a048466f82cb1aed02961af875106d20e746eb805d094a1e046ae8e1d069a128c25380a5177624b45ee840301ba0dac2e486b50276066405380a90749066602e8d5d1c3a128c2528bdd085e01ec0ab84a7177607b461184970dfa38241e684ab0cf104ee03d84a3094a2f740ab81ed1846125c716813b0dfa1ecc8dd8b9c827702740548c99077237c2052c35f0ea20da41ce8dd700ba357470e80a508b60da452d807b03da1e0435b805d1aba38741a68c23092e37c48b68d630402037409d840109860dd40cc85c900c243e20ccc4a508fa2f8a09dc34d07f204ea052c35f0ea20da41ce8dd700f607b402e84a50eaa1f3c3ae86b70eb6357470e834d18461a3c3408497094e2ee44878157085e38241b686b506e606642608517014a37c48b68d63013e028c71d85b51932070c5df83b90b5a38b422c87be814b066403d81ed00ba357470e834d1846125c22e80a50dfa19e486b8e3a86db01746ae8e1d094e12945dc842f07f201ec0ab890f03da0d34611849700be0db43da845b0dfa070c3cf845f0ab238ea22fc6531846125c6f8846322da12ac6b1855d0f7d116e22d845f1c590e961d28df087f7018c28d8372873b017425084a500f605bc22986411b1e076434584a707060e346a4830318b638240ba8059262e337c1f282cb23922da21b4c05d0942129403d816f08a619046c78d5d1c3a0d3425184a717ca2f7c5de893307f60fe409d8dd707060e3462d8b1702ea09740a0c2df19bd04ee25184a706d60da435a87b501320e742a983b31be1017602e8db502820eec716813b1c821a3c34084a1094e382471d85b50cca2fbc5e183e317e5050602e8db50726326402e8db5027639040ee81cd18b605046f88e09021a0ed407e8e2d1c7619944fd4141828201746f98db48d771294251840d2302007c26c914a828301746da813b18b6)) (q (ReplayFast.packedGroup 6 0xd548a29181015e0c0426c8a2e81f3069406f813700ae1a3c0ec81d30d1635746d48d151a8a13c401e820505aa045c0228069048a03e208bcd89026e31448c78116834b037c09b8057083a107c67e8d391b82040c9534117a30a05d430f9176820708141f9868f03b2074c345804500d2091416a80f985920c0409a84e724ae08e206fc393026e015c0ee81cd094e14a4081811707760ed472380f91aba36ac0868369034a31cc6848d2301be343a1b4c1371c8e30d46148c4918ce318462681fd09e633543d840f9826e391c1da868f0d0214a407c8c290b6a145c63040f9826e391c1da81dd039a06946398d091a2a043407c8d0e834b13cc8f884f3062205bc86687050d720694298411786e6104c08b84191a2a31446ff84f30062016c1b6807f02de05d41b48d8886db1b4c3e48c8b1c41045e2098d1918aa380c2798031022e1b4c3e48c8b1c61045e62a805b06da045c03f4413882638d420f8e188827109420c8e2686e7129425184a71aba10348c0802509be0ecc20984251a52319c6fd83731c25104e68c8c551c0637ac1b9c3cb25ce32bc3b1870a82070b6c081436d9b1631540a1c02f25f1040e09b8529059a02be34084a1094a1a2c05740df81fa0f2c2d489ea815f463c6ec405780ae13b42094081804a0eca02bc5290986117c0578057010215e469d813717921a0425084a50d16128c6e58dab01be298c8c7817508a629b43248d5d0f220fd45388a5681bf0b541b9841f0f22460426c8c2e8103015c29484c308be15e40578bc9026e36ac04082cd231d02066e580df02ea116202bc4c308be14a42bc805706e6020435d8791069a02bc5e48137070a040c3f787530d72050c8c282d5231d050e188861f22dd020635d8791083a137202bc6bb0f2214a4261845f0af2107c35d879106a20db429484c308be15e404080af179200bc5f18497069a142430f8621230a05bc1c281030fde1d443ad87810dca1b4c20084030286065402b4509815e2f2418885310f8e1d643f784dd870a040a22fc4a5094e117a261c0af17920c4420984ab80623412209c4a5094e12aa1d2c75b0e1a1e721cec5530ab22b3c69f4103894a129c1ce4081823a046c08187910bbe020208bc16f06d102be1c68dcb071a02bc16d8d03062214a416e852b0076118a081c4a50946045c08e84130f2102be08184db06e60db41c680ae86db129425185c30b8a1e448a28080815f0e9468181fd1a7601a41b984ef0206137426d84d909ae0c442948509098605042958a5b00860db456787911b8e0d343da855f1ab602bc01481270d7a0202261c3a50986340a284c70309de433401f8510874b34ec0348245074a11661668a62874b34ec183869303ba076434582c104e20c0414941038a52040c69d820700d211640408a79074a1e4453186f91a0615e41228045230647dc13d82c906e6189c2e182b105661cdc277841f0be6365c3ed834f0a1243a401484e9013209ac2a982671ab51cde2e184f1007a10748e546f98206287c288c3931b2d11660818d3b00d20c4434781dd03b21a2c1538459060208fc12082451a0643c4279851106e635743c885cd0d7b080c8b68dc70696084438187b50ab23772288cd3b048a14a42f182e1026e050413a8a5a88b3040c69d89e9049247dc22c85111a060b541b984ef1a76171460e872d0eb20e4c6cb803d084e0d7a288c459098700ec1888dcb08c713cc66286fe88b30c4434781dd0a5215e468184f321e2372c8b686ff1bba371c3e287cf222d0e9608186bc81031294253845880af020403f81e300ae015437c843686d31284252864108a50c4628985150942129429483110e6e0e941c98bc906d215e42958463031200c4229892d0c3e2f0a1b4c5130a2a0da41b9850d0e6e0e941c28d3b06222f8c288850f0976130c2528497094600bc60c8463219a1c0c38587090e0e04543c086e30fb21c8460e8c370f22103400f824104f6372c2d98105054530de08e841f0802051420185f30bea055c312864f243530be12184a1094a128c206801f184708fc18a8bc5862e114a1b4c737074a144c28a8311097619046ae8393230a1e445e4816f023a00bc1b481450dc21c2486682d508c50da639b83a507260da239bc5130a2a1cdc5e28427083a0dcc6ae8790983b0b8c1788d6f02360ab25e2c737007a2f142318c19859a0c42606c03d06be1d4408a811b055a4a3c8cf4be3894a129c60e838318312f1625d920e8e6f144c28a8311097614a42bc852b08c635a422e803f0f2235641b946bd9a7609240348c8488b335bc1c18d30862314542898a6309760c4453c845917921af439b8791023a2f141d28369186e0b242314369870a0da25e2c11d083a44023c8c4a5094e35141c18dce8e6f1af41888529059614aa35ec5150a26298c22c8bc90a520dcc31386bd0af2118c0188bc312591af6340868b0a52192422c84a1094a04dc8c7845288b30c4453c85150a26298c25d84c3071a373c5e284590f221cdc35e83730c4e0e4c8e583a48d7b0c4453c8513071a373c5e284590e6e1e4425d8393074a1af43c884bb059243342314737883a1cda5e2c18717891e4601e873787260e92188c5150a26298c28681d90d160c045f184590e6e34ec188803b005e118c5178c44862314542898a6317c6116439b8d3b03b21a2c180850d0622) (ReplayFast.packedGroup 6 0x14ba063c147001e031a429c11b00ad1fd602c87510eb61d4c86c86d30d7231ba1f9c03107e51fbe27892428f8713e43e147bd8bba495a3dbd16925611ec6343927c856f138c15b479189da31e23c6c03906b91e0e34c8a208ecb00b465d474f89da471239bc4f125f51c9e0f3929e8df31a7493746e580764332370c4f123a11b3e01c835e8d7b13b464546bb89da445a349c33b25bd11fe23f92908d17120c8f044af893212ba1fcc16707f10c660af83188d0300fc59c45ad83ce48822ccc34722c115761a387ee8a570804393451783fa1ec2288c6ab0e9d1426073915889cf07140e8811089bb144c28a9002898713c43f044ab813e156c133445f89f60d7a22ec3ad01d60f6a175c60505d5116634486870bc246ba209c56107650fe6118830287ef145411343f3a55601e21e8c1eb02f10f36429885509d10e7e0f281ef03d625a21cec7a30f050dce0f981eb14ed0db62cc84e886d3124c1d49263097207140e484750d0e1c5a15ec0db07ce160c1e842398baa17ea0eec1f9022107660ad818e83a7079c0d641cd83ce06ba086c1e524490296185830914ed015e2e282ac802302940868dbb014a04346d280a50022043467e80570a5207340a08c8319a200246ce8acf0aa6485a0e6c0a50022043467e805700763342086c01100ae1a3c34084a1094e14a40e9805b0472037c017810d09da16d40e68c8b0b521f1c5df8beb0da20f9403e41cd86220af2086c23903a60e4c0088d5d1c1e037c02b81dd039a0da4086836d07960dcc1da8c9f03b238c21b9c68f0d0212842948c8d1bd203f44fa83e30b7a16b21b6c3110942129c6578bbd13ca1adc07e83e90f8231cc279852e86d3128c25383bb076e38c46fb87bd079908e602b81d300b600446ae84a10946129c29481411b5608e46918e0f193e00c41dd83b71c6237dc3de83cb195e2f3c5e8876507d21b4c03e42398a5205040e98011062208e415ec4ab1a1d08e6276805719161f043e486b70e1a32bc1e5823922a631ca11cc311076e12ac68441d38726357402b84a3094e14a462881d3028230a41dd83b71b56318462a8c49189a16a41e5845717a1074e1c9805701be31342948c611b5616a462681dd094207342538bbf17d60f2c1f28c4913ee0edc08640119aba077425081cd094e14a42bc813701be00441c982d5231e36ac0e9823918a2313408985b30aba2efc1f28bea847314a42bc81751b1236140ee81cd022616cc082855c83a707740e68a650226040e526829f12ed0046294857901be04dc0528d5d0022015c6d4811d0206310401782d51afe05d497c86cf0dc205120d2cd1f1569029605283571c520f1a08bd2850f1a1f8a052c0571aba029408b80df007a13c41af87530d72315c6ff411789e2128425285290af214ac6b48d15007e433497d92f10c3e31440c38452814b0b6c052805709e2045c27884a1094a14a42958d23007e433497d870b0c3e1b44229816f030e4c04630411781be00f41af875b0e1a433469140af977e2fac1f289f6814b13c41888529014a15e406f803d06be326c3a940a580ae0294278921109e20d643a986b91916343a052c0570a52037c20a852b014a1284251803f092a3462052c4f106920c4405781170d6e06943da81fd040602920d2c4f106220fdc2e6837500b60b2c61d8cf513ce187c97d41178ea20d72057c4f10aa615645678d0925f6433430f92f113ce3122008c05706920c442948011028215e42958c7719da35a40fe84f31a8a02bc08b82cb1a6217340d28d3903a643346a68703073a1ed20d2c529002215e4295814118ee35a46a280af022e1174347868109460edc1dd83931a7e350c2da8d471a9a097422b85a91645045e6a8841b082e069469c40af815e14a4008857919da13cc08b8d3903a6483a08bc529002215e4295845d0d1e1a041c98d430b6a353412e85a9163102be29480110a5615e467684f300ae1a043458d51059e192469a862725f634e41c9825d1635004625084a3002212546a340118022045c6a8401181be004469c852903a613c41af87570fb202bc6a282390b86467c15e85f2822f037c02b80111a7214a40e984f106be1d443c0875d015e351411c83691a7e115c20184c7022e0e821b4c0df015e351400885291a72074c02b84f106be1d441a4831122da34b46a687f50b9a0b146984011815e351411c80df00ae0e4c61c8d43005e0da469f801109da35321b4cd43187207740e683b5076e351c63b810d03b306a4873401180b60d2418884a50946129c1e5890f17722eec65783f90eca1d7c008839f0f6d02be06f813700ae0764252868b0946129c294835507e6451418283691a720e4c6a18d5d2302103405784df004a0c1c1d98d3f07962ee45b4860b02b2473421a4369894a08e406f84a10a5213c40e98d5d230235442e091cb233e187c65f4239894a128c08e811b1a8a34f469841d3807a00fc2bc8cec834b0eec6a341178796350a07cc1fd0f62453c39340df81f200ec27992d101f200ec27980df219a1c1435c83110a5e36942d48dba81f3037c29481a501f2045c67e84271a51045e09b84a1094a128c08b8239084e46740e98d508473128425284a31a7236a40e9c243081a460400f84d91845045e09b81d9094a1a2c25181d31a72045c6d441d3826e0764252868b0946109c8ce8d51022f)))) (q (q (q (ReplayFast.packedGroup 6 0x15344e24c299382278c4eb8d0f1311271664d831f062634ac4b683070a5215f4614843f138a2d4c3018c391bca0a745988a91169628666878b3e938b25b418385290afa28644db849d0c0630e44ef89c5139930be35286a113bd30a64b689ff05d630a414f8299185d30a66648c2885d725b450c8e1513be26244e082eb13c5388614c8b34935f0a6c4d74e1d968e2a545ac8a2b169938564df829b199e26524dfc9bf05362852707c1550a5203243f486eb02f204fc5d04de982de28664d989bb135e28645e1c605186d271614d86a113c62f0c4e249d996a626de4ec89b693ff37a44ff4b5396a60a7414c8baa9bd3383c14f8e1496a72d0414f8b5293ff37a450649d993b20a6c4ff4e0f975a0a645aa4d2b9a56383c5d9829916ad383e864917c9a5734ac509496d9c1e44ac4b9829b12d9385614e8b449c2707cc69649c58c5e032430189c49c1f29444bf8299147137a64dc829b13b934ae86489e099930a746f246c38b8a1b0a523c6870d1234aa50dca1d0616286a51dca47061628ea64dc0931b811b9e10b8cc88cc337a46fb81550cc231445d6466182aa181419c849903da4a1c64d86e70dd21eec3d691bd0cc231445da41f983f247a2705d2770e89373e05b8dce9c1316c485f4dff8d4a0d0a6fdc129029937e66678a7c98d343646344df796ca2e0c54d8ccf16f937ce6f985b30b563ae26f9ceb70b623b1a6f8c0e707b537a635186a5175937965da8aa516ca343c5d04c378d4a30da50cc29b03d6079450c4de180b62002669ca430616294260dccd3183530e63528c389bbb00c4896820e94e313dc5384dd980e236d25bcc6030c0a2de26ebc1f303ce07b450e43f987f24a4a396c49d0e59373e2b1826e9b970fe415b4d6f838e35ba6e3c209040a09e2656c4f91959370e10b831f04c13706068810e9b6b1a44343868f0cfe36d26ddc40908e536d68bf82409b57122459c4c2993662d2c5988c29167d36a6012814c9b4b0c346874d77838e35da6cec3970b71365e1878d809b0b36143734d8fa19e19aa214c3f5085133b62458ced0e4d30a60f88c28985f2d545ac8b4d185e2cd2687c69903c204fc2f68d0e9b1707849034ce587260ef2175c2eb19c936261048207041649c2337c3150cdd361e20285e0945707943f38a2b1a8936160ca86c48b47136426f85a2837707840dd83429b0304fc0f5848d0fce06ee3a4874b0dd21bd40dd4d0f82aa18146874d7f86020bfc0b3823c9aef07540884d7188260f026b7c1d502251cb630192ba8c9b04fc68742eb83da1264302815506721a8424591bd0f5a1ea4374873325761eec0bc82eb251e193409c802f055e016403e86d10e59358e103820b05fd1e268d4862c837706ec0bc4429a53a10a43c4878e9ab74aec3288d598fe219a26a8c49d0d16193c6a6c7990fad147628e85509a934a940c9925c86db16741b64d479ce605d478f4d458d3217b431547e386261f8a69fc22d00e91f8e1158d3e8e631cc43f14d438092053269fc2b305fd172e2e585f49a7b082c1aa85df09d118de11586369a770acc1804d398616032269ac49308dd19be15992048c6308241038a568c5b18c4337862c9a5334a45a54d318bda19a2696c1e7131134ae23b81cf087934a65a485ed167d34960ab8c3c9a47088412c4d1f80ee486268ec5410b711e0e0f687830bda19cc37c4d15827e06c2687d30b0c55342e012801f01e534260b583048cdb48f43364d0582b210d2681d215250133f603b825a99eb46cc2584aef82aa055c5774cf184560962676d13923790ae615c82e099d33c1c3138f0a99cf1d8c6364ce582aa1a8494092870b661bac3f480c899bf1a7424391bc99a70c3c1848b80999f122c59c4cc986260962662c1552431330e0aa82ea997f10fc1c14cbd8d5647942884cbb83da489c9474cb58a2648ba646cc8d25ed32c656792f6995f1814186862e995b00c46c34ca9a4b605e20ecc4d509a6076264fc03125ce016c8964c9b8d4632660bd90f50c5532363e08c8ba1b231b2644c363073132160b583029907441c3814c79877241ba63bc5590f8531ce2ad857518df1f2c3ea90e90e1a43948664c6d8a36339a633c1e50fcd06d63cc8746836700dc6a092f2836306c40da81b2837706ec0d64c61884e484a037c38300de0a3a62dcbf117420c2c5b847318e624a82628c6a518791b7e21382e50b8a1b7a626c9a9134631261f189a6988b416c82785ab20993106038823e95e728cc584830915e530f60f591e280e701cc11e4c3b94560d0a5b4c6a503d62da25cbcb9707ca2eb261cc1eb186f0d0c515862e986b055c0aa8b78985f07b4614c6050f05308e85c85ab217530762d59072983330642d985b11ee530667b485ab1ecd2f8e302815522cd2f46034806706092f3e77280fb1ce52f2635181ed09651b8669586e097874aec3f14227a1b6089a3b1c7150ec644c25ddc03321892c8e0f98b2296d34a3c95c834294c700bc7364a2f945e298c7f44a2f8b5628ba59cd1bb226e1442591c6ab24521442567d17500f929c602d8a5a863308ac18c4a6d8db632ca064c6050c5d031606480030189298e2d88fd494b700cc03e91410fc101ee03d862e94af03941474a2f8b663f5a510c2890b4527ae28a852f0f821f1c86c875921da0d724f3c5c502360aba496c039121f342c1ae48558a2a) (ReplayFast.packedGroup 6 0x4adc01440118022017287cc54b0d5a16f287ac4ff083a04749644cb180b616ac2768cb0a1db156496a50e78d4e1a745da50db980e30442428ac6a1af13c43c650cf89ee1e32510c5631441384e27f8e12935f07a44d74d3b8c2a34ea3f1c6150fc5330e1868cc28cdf18543374c858c363212039c52700e505460aa8150a1930d4c5ae50c5a21e0d6285fc7790f991e8e24787a30ea93c8605c846d03413bde20f8ef69bcb3c846f28f289e43106c2138f20a0b700f401f8f1ea0af12242418b20a0231de43e684bc95db0c2c57645238a4608ea801c55f232214aa6dacdb5160d3db65a784529443148c5104f538ab2156c80841bb827e06ea28ec5030a393afe5838af106162c9a731c42106bd390605592e29c67483467f4e2d8842105475f4e2789f63faa710cf3b1e96106c7a14e1d823a10748cf4e1589e6430a709c4f709e23fa2707c4f309f213fc8414e0b8a2a48ba6fbcdf7084e107482b4df7a086107c81d4de99bd2397c731841b1cd137a66f48427083a3afa6f4cea9083e3a8a6f2c41d1fc137660248dfa9b9f3ebc78d841f1f6d36d6592829b15bd0fce02c83f2947b0c2c51e4d8f807a109c89e44118bbe10426a4c03b1cbd343e27c90cc898713dc8a443a580660e942614c3780b601648014a9d861a2d7a137c26f15391a3e348868f14834a0c2064a1b83d60c3c3018c3684df0c3c50d40a5814a09bc1878a4099933db420d8f5285df182c39982ee96fb2df41848a749977049c0a64c3d87520f6a617cdfb0bc12dfe339833094e70c4c6b1816b190a34ec53940cb84d6032c13c4b5d81a20f0254eca9d0612289250cc0d103b9172609485e085d716b4888921e84df02945bf41f794920c245ae41cd987a0a7c6f4417182e20bac348868f042e0c7c13c856304de373c05981cd03ee077c0af8dd9012a095a0e6c2eb042e09e41318c9b143230bc65d920313fe343c24585c9243e064c39f87af0dea16b407f81cc9977326c901829f053227fc45d88b7152a2cec0fa921f0326122c2d6873f01fe1bd40e64c2f985e480c6f44c2f85320a7c9018b589433480c64d8d2b13fe26fc7098a190ca22d94614c5ed090e469250ccc2913a105c690181708d273bc407d8e928b83170494c462380c608a213fc529019105c664d896d02e228640f48c9b1a560bac1898623187a1a643498d0f168e2e1c0c9827f0e7e1bd45d089db891a47b2396c69922451a4e0f4830f05322a5459d87e70e8a1ce46c74623862607a464d8d2b0afa0a7c350829d1bd2343c59b9309091a04fc0c98d49035a0a9c377910d0e5a27620b8cc9b12da28644df8c9b135e34ac617831302e2277c4ca89bb13a20c3c3f3927904fd05c664d8313042e26bc6958c2f05d615f46148db5032632ec664830f136609fc39f87390e761bd43f8862313aa1a4c0b88de48c4736d4311848513b5188e328833722c6188c3eb849b13b70da44ed4db5936e2622664cc9b062630a410b89af1a5630bc1758193199226cc6da827f0e7e1bd46f2c1ad091a275a13fc1930ca20cdc2be8689254a487c153827f221a0c044ec814f093a180c8b34db599360bac10b8cc9027e275a6c7c21723f6487a664c9af23f6332265dc9ff091646f43d482790e7248d2614c9b11399286664d8d2b12da198461481e9061a32ec6f28c9b1a5630a44b68a190cc1340e6c7921e99930a6c3f389b11c16261a614cc9b12da26bc6958661061a32ec6144a19861a286265dc605061a30dc2948155061a31445b48077044227124e0c3770879198633089c0938b085c12d42eb938a0baa398c5b30b62430a175c73119360bac22689fe96a74c2465d8ba0935f07ac0f089888e63326c695873116a626ba61ecde905322d625a9c8bd12da03340698b53060e0c4c61e4cbb85322d3261ec6610c0a28646f282991c39286614f829d1bd2286468749af993634ac39889ae96cb30f44eb49af917a1a2410b8b65135d30f64fb829b13692d964b68313138205541838217185e30a461e921516d112ce0f984b2966302546e142eb938a326c3988b31063e0baa4dfc9bf13c526be71389ae96a7289c344821707f226ba175c2eb19361cc4598c6891c5a085c4d7c26104b201a46da4661935e0a7c71042eb8afa326c3988b3112da0bac18983070952085c5b28b53020a0fa43304b65935e0a7c6fb42eb862625b41838b6505d6270410b85b316a52d964ef8e1513752d4e3518d0319752cc664d8d2b138b1cc42dc49b78536261a208c133082126be6648b648e632cc42268217138a2cc404a82571936153445e85290d1227fc7138221088e34ac351873103e22d4c7078d0f0c0637a424591bd0f5a1f943148d290bda0a745d047318d4626dc301873113c6275c94689888e6326bc18587311a71389609b82e09c1f0a7c14c81ef1c762cd2598c9c519361a242a688bd1c4e2cc2687caa517870a745484b31993615344b68d2b1786343c7198de90d3207a4598829d16ca383c5524b31966228645484de9976a0a745a54d0f853e0a641878b3516b22a546878b4c978715344b68e25185215344b6852903d638946f4829b1786271a71dc605061630da719c30d1992306a673c27d19cd38b645e8e279ac6033406983f8938327044d7c9af138d27264e490fb1c4b0c3c18689c0939327844c083091391332614e8b30938b)) (q (ReplayFast.packedGroup 6 0x126421f8be51667111460485ed18151f36186910d16f50fae00a8da884d3065c13485a909de127c24c83eb0ef21df43e687c707fb4c1c26085748747199425e4269832e13bc6238db907461084213841b1c5e338c70f83fd0872376c1b786b704d21d446fa835d007230ca1fec129093a1264206846509260f046018dd908a217b460043a389de36e424e849906b21d4435b878106de0ff46ed8e1f08722f7459983a297bb126c24e8bdc84d3127c24d826889231e942484c47893e12641c98c5f070a376c71f836e98670e6c64b4c2d8ebe0dba2b8c559074243742b847a187421e8468047778ef21da2109c01f029901ae1b1821300d6127c24c8db9185a30cc3bb8d2698671d741d083b91b3530b60358db9190230b46d9849f093236e42d483eb0efa1f1c3bc87cd25aa13049834c2d8a0633ec07f849f09320fb43bf83718e1a4662109c06b032e36e46d68665093e12642d8901107d501ae0cb84d109d601ac1098c33007a0dc421083590ea230b43c083fc86e313442758e2f19ae0dc43bb87790d6e1d4c1b783591ba2106c9628e1698671344275848f06ba30b63a887530d6e1de41b783711c5e387c6ed84210872102c1d1c49f093a0ef41d48bb886e3127c24c8dbe842701ac0cb84d109d6127c24c82130072123c1ae87510ea61adc3ae877906de041c1f585a91c3e376c6fa84650872102a109c19709d6084c20d83fd0f0a1d5c1ac42698ec21adc3b587510746000c1ae4213832e01ac109847909a2127c24e849906e20dbc134842722061d4c3bc83eb0b52387c6ed843908162cce2498bde86e313ac24f849b09321d8435b877b0ed61d441f5835d0b52000c1d18c9684d3134424f849904d20fac2d48e1f19c64b146ed426989a213ac24f849b0eee1de43ae875306ba000c1d18c530772379c9628dc484271344275849f093232742d483eb0eee1de435b875306de440c1ac841b166504262d98268820f127c24d8dde80d7065c268806b0426140c1b887510eb604243ae870d020e317c61983a1007e39146238c4f08ca463428b8c2c820f1d4c3bc87510eba127c24c810707420fb407e8e3318e20ee46834c538772331a599cc9118d64b14643437189d61f8462f8c33007e4552084c7570f4a042462f8c5308423402084c7510d6e1344275849f093a00cc24781090842109c70b8cd7258a42fc6e8410989d60422083c107020a35aa109c4eb18b2084c715842102130414084421389d600cc2478e1b09a202c48c68cdd084e084a058c4651bde1f843a8875d074238e2035c19709d602c4035850b008a0dc4213841b19ba386c2c5c1871bf50dc624f84991ace0d62109c49b093a126407acbdd087e2f92035c0b109a213ac24f849d01ea014c035858b06b21d443ab86b70eba1e043d2837107420ff46808dcd1b8a374459982128b1703d403580530a0602c424f849d084e106c65387510d6e0dc42c58cc11b99329e60b9155194e344c01c81871bb231c207ac0f50426010c0c38547012d084e0588503093e12641098ca72206359e3a987791a4f16c41f54d01893612648af4213816216c413440b189d6041c01f848f182e1d443ad875d0e1a1adc70f8d010162145c67140b189aa134c24f849b008604a40148099074637d405880bb193a084c6b34d01893e1274029806b06e2376a247c41b22b1041e2478e3881eb03d4083805300d6127c24e84991ad60fb43bb86b706e2162e6ea85031a01041e07a84d1093e127424c9161084e106c2c58d6b07da1ddc3bc86b70ea64554000810706e2140c6808ca7258a344a2c5c0f509d6127c24c858b1a4e0d728b0c0f509d604228acc35f23b60ff264bce2f193a0ee46fa43fd893612742e183fc8b1700fc083848f8a063482084c49f09320fb48988358820f00f401c802b09aa134c24b8c25192e3374084810721d6162a1cec49b093a170c20b848f073a0ff2247c49b0932199420b848e9c8b126c24e841b0b8639141b04cc1807e13442759159190e33fc9098cd50842109c6e28dd1166633028acc49b093245641b087510eae1d743d283a11b8a0ee46e8915f8cca123a8acc427198245160c38dd89c8b476c1fe43a1893e126c2ac83a09c7f1d843bd810507d90dbe24f849d06dd377e05083a287ff126c24e811d07fd1e863ae87a0832f065c7224dbf8b520faa632c1290051065e0cb8dbf093e127424c83911c7e16a41c9838507d631946ef87770d6e4b3285fc05b06e135ae24f8499182e349e89883ec832f065c96c8d2699471dec3834269893e12648a24197832e328c24f849904e635ac722855b0b6213dc2ba90bf07d5065e07f8039093e12641f687790ea6455472240a7a1d2029c13481970d6917362e682ac874f15641d350038402400a65ec1f31979454619e86110d2943e62cb90f8a197432c120514f89fa4b0a8a5c19324ba487a2edc01d01d208fc2df45d78bb6175c34a4faf882e3eba7edc41b1fb5451660b913107d544f6290823ea26f0fc4898c77b0ea944b62e885cf0d2944ae32784810ccd448e35691288c1f183c30684e8a22f153c190821704c118be301862ea2230ddc93d4ae1a20e2b844d4829916112d965a98b64a20f441c14f829b1335441e56b829d134144062ee8029238201a414a4d3f961626ac14f8b2a852f081c14b4085810a34fa87dc4e309ca) (ReplayFast.packedGroup 6 0x51c2fa914f00c6018402f81e103461b1437d81c30f521cec39a872d251e0ca46b992a514f23864200836b1715004638583891ba60d240a083d50d82018c1ca801082830e540a0464d891e3154649803709fe4334385875906be167c71a8d5d1c3210741cb81408b3f109c20d8cd91ad2386226ad2470fc1123e649803701f6123c6f580a101860664365448fa2da357c0d984f91c61066625284a700b2016c0cc43d5823a046c1ea44038b8a170c1eacd7314f238621e9c69d0cd90e0608e841f057f170c201419d833a04d2113c22704cd099627992e7245a309a0eccc832199070624581e7234906fe24087f283731e643c741099b0a05e2047c33f0b3e1a52035c109011e01ac2f18677093e06e40e08671093a10fc225844d17722e4c5e58a59061e19345544109811e127c24c849d178e111424e8499093e023c5e38aab021201ac33b81b9038219c45ea8bbd03b2178c2ea844714ba06fc326419f833e123a0ecc49d0932127c5e384450bf506fe183830d221a2daa084c06b0a0a141c28081bf1c7236e40848d20837f16c4047806b0a02127c24c85b917a5039e8fe866881631ab42fd408f81ce02c41c0808f0cfe19ec0358677093a126431e83a907b21c5c0df85fb039203ac21c92c517be2afc2298c01180645e41c6801703b20c1c5158ba881cf0da4058c0b101ce0f4c21f844d07a902c604783d301ce126c24c849d17ee0c1c33f867d06ee111c0588a6f08221f32073c3d3011e19fc03585e30cee126c0dc81c10ce2127424c826517ee0ddc22383df14de039c64c8105140909961e9849d011e1ac424d843f17f216c430f806b0bc6099415f8d9287a7023c1e9849b093a12645fb86af17f50f4e21f808f00d6126c24c863d18110e06047867f0cfa01ac2f185d50ba60e0426a86af07a6099633e8677093606e4338849d174e2fec132849d09362e9c18383d5061648145bb45b58cd248746ff44d5870201ac2e9808f0cfe19f424d849d09322fdc1e9c37701610e0603585d3011e19fc33d83a9037f0f641e98716816302c41ef408f80d616d40df85d3011e0ddc134408f89aa023c24d849907522f920dfc5b509aa023c24c8a69157a24d40df836d07520e020dfc49909aa023c035895914d214048998beb075201ac28284790bc619d40df81b909320f0455a8a6b17dd2af61aa835306a2313a534c4d514d1256626a895914d3126c047849917c925662da83a906ee321a2dac4d5093a12640478bde89ab10fc047836917b90f5624d849d174e0c3c53443bf861628aa047c08f07aa0efc04783690b6a023c1ea849b093a2ff45d38d97089a29a21dfc49b093a0da455e408f8b6a187c1ea806b093a12640478abf093a12646018497091a30841df8595225a13542fd43bf893a126424d8bf70cea06fc0dc8bff1806178c1d48c810ba617ec4ac8505077d023e1ea849d0932300c24d8bf700d6178c33a81bf0372023c282850122662ffc23c83a907822afc535c0bf12b347f48b1408f88f216d430f806b07aa127424c8c0309362fdc2f18675037e06e433885fb0ba2174c1d48477157e07448688bff148e458c0478a6a8b6b16d424e83d509322afc4ac8a6b1806123424e849900d6300c2f18675037e06e43388669011f1fdc37a81af017e127424c80ff13fa2c7c073808e92b30f542da806b093a126455f849d0932178c33a81bf037219c45238c028b6b0f5424d849d08960da45fd43d587aa16d421f849b0932111460445b58932126c4ac83d5087e0ddc0738a05088e01ac2f18677093606e40e08671093229bc2da8b7b061a041464c45b5969e104488683131641135628085b487ab0f541d4923e87af1f2c88943d5888a1a244ac81d507ae10f4203806b0ba60d541ea80ef01d613542fd80290a0a14041e08041073125664ac83771879135626a84e50bf5291e246925913b5257628085fa92b3126c24c843f088a0ddc93d83df02e22c822f7c5490b79123e0ce802887a707441e98476832f48dc1a1406b832e126c24e8499188e291c0358b3317ed09a61ec83db0d1202c60ea843c80d72f34134819718d601ac24783d907b61a1c0e8847680d731ac5e680b100d60f62058ca4704d2065c1c58385071a36cc62c84fb084202c4715406b98d6291c6238bcd04d201ac0cb849d0932256460185ef12ba0e2c1c28db318e21084715495d8b2a127424c8bff07ba2d446f8829d13f925661aa8405088a0db44ac85ed12b9321e1ec83db0d0e4942640c46f08e21a1c9304c6b948e311c0cb849f093a12645e38bd70bda31aa629ccd52331291e6238bcd00d6314c24f849b09322ef449a8be5126e0ddc1c08a47080a0db2629cc47093a12645ef4c47889610fc0cb849b093a314c21f819706d2127c24e8c4698e309a40cb838b071a123c6d980b118b10e061ec871708720e040e88c3308ed313e52383d89867196432d84e8979b127c24e849918660ea46278bc7179a112c5e54bcd98660ea424e8c4f093e065c5dc849d093e2f32627cc4f18660ea424f8499087e31ae2228bd4989f30cc1d48197087e127c24c8bbd0bda2f5a619cc33189d317e07383de989f127424d8197189e314e5fd8bdd093612742f68bfc989f126c24c849d08962fda623cbb917962f362f68bcc891f0e141c6838b18b236cc70d803309f6123a619c1970936))) (q (q (ReplayFast.packedGroup 6 0x78c5ae882483a70f3c459833b03a624244828699179623e45e38901118e19e446c8193063a1bf45e38901109e23ec0ab8b6a918f126c24f88fd06d223da427c35106aa2d3c22188c702aa213a5e5c65111b12f1e47c81d312121a64482849903ce122c8de87a92576236247cc3cf11660d441a9857d0b1a0f6447b431d879e22cc1a8835301b203844128df111ed074e22589010916079c34e83cf00460d3c26d835511f223640c98651237a46943d487ab0e721bc495289db03a60a9c4278137083e109c18e83232076090446382e51e5d2cce1a8835316652ee60498398879f0f3c5d4c34f21912e9e05f9224923b126424e849f123a2144221891697271a8c256492187ca0fa4490486790ce2d3c43b4b7b83ea16b25bbcb77091a122c49b4b7790e6121c43f490586a20d543028603118e2d3c47d43cf869e0d4c1e783bc896302fc1e043cf88f20f8447b8825079e054c48083e503e221b48948697121a2dec2584773869e0d4c1de43cf904a1dcc5c940e78326194419b869b0b060f9c06d849f091a48948ff80e70dde15bc1e7477396ee24141f088f70b060f9c06d849f04f60d141a78353077a0f0423c8493017e23f4436890d11f20654327869b174e15bc46c8337244a1bbc07383cf8e721dcc3dd85e9243e0f3c15e851920052e9e482869b23fe23625c9c905104a0f8447b83e7120207c4436890d0b5a2dee3d586f116f52e2e83792d91fa52dee245834f06a60f0405f922511b12dde0f48b6b889a213a1f0c5a106a20d4c07883e096a315241cc4b338b2a0f62495c35106aa05540ab88cf919e2d3c4954537899a136429b8ffa8d17193c34586990bda1e5c6ac4b21a43e49e46334abd8b620baa554c29f160d29fe89883ee94f73dac20e90ae94f3122c0f391b094ef2284444829b112529be3368b2c94db333c4c248139126204c14c888894d72ce44d34a69956e2e845f58ccf17e5297e33d85e094b3119424a4a538d3a122c6814a49851209e2522cb1307ca2c9251ac99505322a52515c96b145a0a7c5194a259c1e384c7da84ed1f6528665178e0f25ae27ae4f585b3183927ae83885b12105256614f8b00926b13c41ac43f784fa156c1fb800b04cd1d3e2ad874e90bb3ffc84186092031216e2cc8039248d0f5e87483d68fbf13ec8e3467789be19da3e6c03d06b91e660228217012d0abe2e282ae8f1f13c44f5476f89e21454487473593420c2c4ce472784221bfe38387050f9e1ae437f84c10e9d1c6e7d292d9207d1b6603990d323ba44341c146cb87ca297a360c15f188101762e2805c8d77186c684441188ca104233bc26d1009017e016805e8ceb08fc8b8806d21e119c618491d48cdb26b414f8b0c8c1313e413e85b118e5181e21086ce8beb09f425544a5894a48c21b9ca5306e6260414f8a7b240628d21b9ca250bea0dcc53d45f594fe182453b848b0c0e039487882630d3a17d452485b11a050dce901866d038e29fc529860914ee181c07290f104c60a541b9869d10be216c1368a49243e1ce43a28343060e1fb411b8d3b1a3a13a2336ca7f0c1229dc30380e521e2098c524921f03261cfc37a8111017e1c9a304c64d1302181c3048a7b0ccf1ac42dd460794a6165c53d86670c0e193453b4667853e2602326c0e51431181e53f859714f6181c4c08609853e294a303ca350b2e29ec2d08a6107c628942fa8a570b5a1eac3ee86f10f521a9c24f857d04f621741158a4514921ce424586510326487c95d866b21fe1c9c303860921f917d613182eb1491173660d8a7a8b3f010c63245798672055437e45458bd615bc333453d9e92107482043d589f20f52298cdf71c41129e2088b4e824304842e642a982420aa42e6449789e60842194c1210651123e29e854509d1100e27f84f3207d10062788e2687ab00dc629436b89ae133c2a8429784120a5a199c33f0d62165c34a431185620bf20a3c31118fe09dc1888223059e36dc67c84f9028e0c4411187df1ada355c2ad8333000e35f417282110e060b7487481151b7a099c00780568623051c6ab8db7066612ac38d876f000e31b46ca81471aae36dc19984ab21d21f2c2ad92d51b620e3c0a38d571b6e0ccc255871d0db64c7405f8c3f1b06442a0a3c14704e233e20d3c4f9034e46620d1d199006e0666536870a828f36dc19f92eb1b3215646d087c2828307ac0f7897c80bb145417285310f82436408a8229001a0ab2008c0111a3209dc02e8c5501430e4c1e3405d802234640508579005e066402e83111c06041403e86d30f924c1c71840dfa55201f2050ce31072236bc70184f701be324c2d880a10eaa1f3c0088d1904e6444c6af40a1872236bc27b80a106b1037e1c880bf078d02860088d190b3e38d416f8d5d19b2107470c40618db2051202fc0fb19610046701805f00ba4b646d780611ba60e2462a92e70e0e1f3c00883b71bd61aec718406180be017400892d91b5e0edc6f58e311c060024668405fa5b20e446d74011992600446f58e3123321c1c3e7916d1abe156c27c85750b62380a008c48f18aa19346d7801109e60182008cc930142123c62a864d1b5e0e246e98349006e07f4866870b02820f54360806301be004402f8e3481bf037c030c39500b9017e2018037219a1c243ec870b0dc61c0c3c080a1069207f460f84a1092e129c1ea86c12592) (ReplayFast.packedGroup 6 0x1b1437781aa85d31a748de426780ee3702084c49b027e0422086c2e904ce04344754267901a1a8c133831d08de121c5c987ad0fca0d141e28443079a18a429481d3061e04344478b311095110e1e2880d04ce0c74237848717261eb43f28d45079b0d441aa8b4f021a203430188e4878b2034133831d08de121c5c987ad0fca043446186051a8a0c2c0e94345901a138418e42e9889a0c74086880d05d20c7413384e309a617ec013834f00360d5483a90af083a0534491431d821a2382133c10d11c2138c26985fb101a099c1e68773068a110c18e84930b060f2c1e2810d11d204341fa88e48b071074013801b06a224047ad431d879a110c20e834504ce138c26985fb021a2034013834f00360d4443588eb063a23741e58f5b029a061c223839911ca14a430191ac88870d1413384e309a617ec086835106a60d5484683cb0b0623ac46e8b331be2110a2c1c80d08de0f341a8834509c6134c2fd8355211a099c1e58773078a11341aa8027003605347b7803d0952203434c8351211a0f2c7118479021a124c2c2864f0b0611843cb87f12256359c8aa458590f604fc42545838d3201ac1a88353032a193c437884710ce21dc1ec929d0afa4ba2270c5ed08df043447a43cd879a11bc27184d30bf60434406834f11ea23a42f68481210111be27184d30bf60434406834f06a20d4c64388f511ba17b48b943cd89c6134c2fd810d101a0d3c1aa83cd05d241ea1e6c4e309a617ec086834f06a20d4c1a29173079a2374475831d863a2ccc221c82107d223ba1e6c34f09c6134c2fd834506a60d448b9810d101a009c00d8493078a0f341fa887b089a0534221884a879b0d3c271802709a6138426d801b10ee11340a683cd088704fc7ab43c586a20d4c1aa842d04d2110c465892710de36944284345821a0ba4406426789c6134c2fd810d101a0d3c1a9826720d60ba62f688f484cf138c26985fb004e006c1a9835505d20f14210841b084e099c1a28f5e878b0ba427184d30bf6009c00d835306aa427c20a841d04ce3d841a2c90109290ba627184d30bf604344068027069e006c1a8835306aa23d443585ed091a428c84f8493083a23ac7b081e7029a061c223839911ca14a430191aa84cf0d3c1a9835520d2427420d90a2828b1814185862a821b099c40681450d320434439886703a61134423830f03d630ec6a24267821a20340a2887f10e6074c0e2c65103e630a20dfc881037206fa0a2c885021b074c406810d038a257c0f386a3127e05148de87a90f661d34133864b06a60d5432b895308ee1eac37891b90a2246dc4308307026e465c04a88aa84cf1ce4351849916ba064c19b87bb04ce22fc1e7851106160cc418388d704c6493445542678b1a161447e8926838b20340868267038a1a940e9426786a60d5432586571a6a254a0e2c80d066e043449f814516ba0d441a98355038a249c1f08b3306d222fc4b282691282254c2c288cf12950716406810d127e05145ae81c512ca1dcc249895304ce054c45f4267893e064c19b835106aa163407086790f7e1d0c3f9894b169e110c46b886103c215e20e2c49f101a0cdc086893f028a2d741a883550b0619e43df86ed0e86071442283c50926254c3f9894b169e110c46b8861061a20946c541c5893e20340868b5d066e160c0c981e301b6459c412844d10c105161a9835508f2120c2448953028a257a086c35306aa043423c8b77090a12344988145a4d6046623781c50cf612e2086c10d03ca074a086c64d105a2474086891310be203434c865103260cdc48288b5079e0ba42be85830b0e16240a28741023247ac37e4145821a201c40686990ca20d143fc866921fe19ac2f2911c8233064c37b8741035e46d490f809f006a0464133924b02890ba634c865103260cdc33c8d5b0dee1d343a085eb035e46d463382e9254924163288193066e0d3c1a9858d0cf21bdc25881ae905b04341f0831d166622d4416829d12751936086885f101a1a643288193066e0784495864d116a23c44898905063a0364416490586a20d4c1aa90f7126e0da413483d9128215f48b348f1893e2432326c92b03c220341f083cf12260c3c59c8917093e24dc3a581c30c9a2412086c80d069e17b434c86510cd21fdc37a835303a612c408648cf9a9a1fca0ddc6a5061e06ea42fc80d06a20d5442f488187ea341242fc6030c0a233a41ec34f06a22ee2406c83d10be256c49e880d068a169447889670d3a22040fa91a692473dac20d8f4e90bf1dcc249894f087e251c41e8881127a2ccc49183f512c22f3409f844d10bd2f361a8835306aa3d7c7b183cb1eb12586013801b120120f65d4883d121225825e5c51323252f1e0b883d896d70a7c4694b5d86a20d543018b5c9283127424d8940878b0d3c1a983c4922f0c3c63348cb86a20d544658b4f122d20961a8835502ae05544124b5d8c0a20921e2c0d10789219e1a883550c061814433490d8b1a3292484c29f03a5241606d882c920311340a648fd966625920d6c1e5032a06b247dc61105fd0ba601a82e891f31afc1ac48f789ee15642ba87cb0fa61d743ac872906b92366018810b89f2042a45ec3e11179231e018851b03b122ce34e8cec90db091c11f484f89ee15d488787e08c47146c311482591ae2d3c4a5431d86a20d4c6f841d3921a21b41a7835303a6)) (q (ReplayFast.packedGroup 6 0xc47024011894238a400846e18dc2188a2aec7f50ab9209608a81209047440c3a881150236171442984fb2206369c3ab830d260920861728120903f1484436481da25208f240dc05b074f041440042bf874e003c15f476d89fa1db240cc70d19fd205629f84e8894720545de44a18942206455d44a18942128c086881b08f61204565481b894612840868ac5090e2b0240cc4a1094620645598ab490331284251848b090a2f92197c1eb053638ec0aa82210a5233f419748178c16341240ac3e507ce2faa409c5f90bee13a2407c29915bd09fe407920304fd06d624281b4902330c486e8d4e8b0705540ab8582901f056413d8812901b03bc014480b861637fa0dac195238606d4633480987ce31223b1c05b020a2b3c62b419981f600c40cc91988c671a2433f86488b071d8c31145358a42081c280863b0c6644b42b384e88a6714d425d8532837306e42c14537812a445a00dc01b0a6d201e00d926c8cef006c33b459f8036167a247c01b091d201600d8c32833f006c0cf480380364402307c01b0c1d1ffe00d92088ff3006c53943f980360fe21b6c01b06d9116600d84588f7b006c3de47b780361eda3f9c01b25251dd600d91348ee7006c8b440cf8036033a396c01b0ffd1bb600d91ae8dcf006c40246ab803643520adc01b02b5059600d81648053006c01444e9803613a2351c4f7100519360f388b2810b03b404243e189ca0f8215bc4e5056d12ce35584b28c0f13ec303440189fe10020a0c1f302810cce25083328623058c18846298d56439a035c06b199917be0358da28bd701ac62545e580d6381a2dec06b1c0116be0358d0c8b1b01ac647458980d638322c3c06b1bc516160358dfc8afb01ac708450980d63722271c01b04f605648e044e186722f8a26dc1e719e90546101815088ef07844ed4433861e30e21f0c6151b950cbe1878c5085cf13e463742b78c2a0ada15ec1e10e590a6e1848b68852f1a9469c406fa3ba01ba13fc27f02b20a6414d883884ff0564411829d120506fe0ac827b14ed05661f0815904fe18c414b81bf07ca0af441c427f82b20f8413f8207041218c42ee828f0d1203546c48823103e206c42088110ca207cc19c8499032616b424587a9197a1ce436282e7065d09fe219889307c210cc2ee86891b1223141f0815908660824103911912061a9c13f8207040a095c513809500ee2134940854f120d09fe1028207060e0c7c190884d120e4a045e480770f5a096c3f2827e886705641f0829f057a228410282070bba1a246c488d116460c1c1848257012a215a0dfc1bf040e082488c891e82b305641f082bd12aa18c441a829f11fd0af6103820922310a5e0ac83e1037e0af414b8834857b05641f081bf07d20f9c48d429787c6209a0dfc0f10b420a5a0acc3e10bba081c104828f039219fc0ac84b8837306e43f9415987c218c42ee820724d2082488c86891b1211e4249843f08ee136c6e380bf02b224a44a488e3101221d4073894282b30f842ee8207041244643448d890afa0564473843310d1056624f83e10bba081c1049119051e03543448d890afa0cdc0df888312c623544a881e303260af430581590cae16bc8b341bf866e127c1f085dd0d1236241048207051e03542be91190ca206fc497893910e223340cd869b03c649920dfc3e10bba1a246c48207041244640df880b10f22534073c1e301cd06fe3f981bf03361e7c43286f72565136e420881b103e20cc41581bf105d11de49288c91222245446d81bf123110ce46088df11da23cc19c860b0d36354215ec29f1216064c19b81e3093e194434d866b0fee1fc43ba81c30f7610cc15e41bf8c1606fa1f0c3e1240622221f0c8af11720a7c4448c9b102d0f3e661929b25490d560f092a509161cfc3d782e886a71484126918286a318d431e8694869f1ab42f741d38ab62eea086c483091a1224605410983ce07940f189dc81c32c5c5438b01199e2c72013cb1912b22692011c3e7053e2bfa00dc023004e074c00d829f0d52043422883cf0b4a2ea440788311032055c1f088151052445c1f18d1e804f04342258027106e161c44e402783a60a7c00dc02724060434228844b12ae216400d81d31076038446980270046043440c86ab07c224846628077222d006e01380930035009e26d810c80371384086893b0046009c1a7801b06a20d541cc863f0c8e053429840e1821a0c5c0708585114903862c284e3021a0d441a780e123162d42070c10d0d5a16140e9833509c6008c1a8835306aa14248918549237e16f418e8687029e073c23b8849112e223444c889b03d6038408488628b0b04342c285878126445a2c2c4e3240621641a88355169e25140ab81d3021a008c41d858500ee112c4ab86ab243222f449045838c1622021a2c27304c1008e01183450b05008e2c1810d08a2008a2c2d1170219008e086854f0046203c48485b910b1160e011884909c7114408640239752008a270c10d069e0d445a844db914a134e2a485b888df0f2c7e543cf888a0432011c02303a604342259117111e226444e91b910c5008e0b7918b072e008c22181d324062062011c39702de462c086830708de207401183cf21f22daa237c30903a5008e8c5802309b609043cc8258888708ac37343cd8eba39021e2c21704ad0d16086854f10790c7630883028357) (ReplayFast.packedGroup 6 0x23bc52482370bb213a2401c3c111a60f1a023c2bb13ca011c401832693cb0e34166832704f249ec1e083c7120e29647b6480392a6253404b88030d122f424edc90b078d209e26c882692cf25344a9880315c125965d68ac714ea3604608495f808a257c570482d955a26541f28ac6901331345228c4d101220b2149ca5723ce0a4c69d877292c70c3c5954961a4ea1ef2419c493096a456c419495fa32a474a4adc6bb08a5256696c8de48ff31a943fc4293a57e01a495e80e50525255e11b84e892ab22cc0e54953802e461a4a8c0730a4e01ba403c52b21c2353a3cdc4a90f351fe61878d248f4f00f43d341458d4a05122eec5dd100d19de26786768c37186c3fc47b78c621eda373c6310dcd05760f3912e810b0574042493d927a09fa318c63104fd253e0468087012609fc0144833844220ca478c1e1148d135601984d48d430cec47840a78402029a345c4830d15151635085448fe7358c3f9494d802a450a38bc8c90bc21c5c274435b807a0d6a2b5c94504fe15aa4a5d2eb078124ee58089a505322b6a1d9c3b307811e1e2ea893a824333bc3c3812091cf1064473907a86ab2be45428355161925265838b27061e28c23ffcf9f242640e22dac6990b69072e6b187fe814b02940e5494796362bb4580412f825e077a4a2cd9d1b81250e65992332229250657c8ae706162bf2494c929127f2ca45188b17160e3604544456b8dda15aa472d0bd11ca41dc29a493d81a2371a2ecc11109ce1762252c4a50d2924ee2e98134926f165c2914931908e08f2497c54109d11b5636a9112925b052c0a4802890f713dc862857490f341049098fa68b2716442c988789067001c419437f89de21ea1bec37d06fe11d20cfc19f08e124ae94b8a86817b073c05e86aa925328c4583830915e12226418814c906b20d444449278912121c54743d389160f4a492c18b1102248e01f8ede91f300f47654401880223e2490caeb06162bfa428c2b110a1247e5468a8306162a1223dc47b1589247689b878c923700fc3b744cd899a13642fd43b3876611ac1e347778172067c1d9465394fe45521f7c3cb07de1ddc720455fa3420482055c55f01560f2c97086528d5b0f2c650877707dd006e356801b255e16dc32485911025246657b8b0d06162cba48bc2c1059a0c02387c70f0c4524562a682609227055469b928e92230e5c42648c5a0ca3d3420f905e8bb31764462490f83d638ea486c8c9078d242e249920092130f041e38907892644222b5c56b09d1241641d8256898713ec27f84c31fd920ee290883a920705d487a49018512095a3cdc79b091611f456148ff8c360fe238bc3c1078e0ebc24a43ad875a1c5a1dfc605077d23f6459869491eb0cfc14890f100da23aa479c06d047d23be18182bb0609149613d8159067e1a5414a88b30a4a08fa476c315240923ae419823e91d323a47d884251f6d23a621184271fcd239e211853491cb14d421390bc8c2f04d401444a5894a185c27448e382b643ea470c2dd185d223e4478bb691bf275c4fc830b1385072e5b181cb175d23760f6897291b701bc1cc48d793ca0f8c4fa48d5900a361a424c4df1091234e232910891a310742138f0c919f20dc8bc48cd9d9e3b5c20d8ed2919712dc0fd48c994b20f02462c5d70269230e5d08a6506122dc2460c8c10846109482148c1a07a109c82c48bf88423d1245ecbed17ea122c55c48b995a2121c56448b59e8a416420f90529167186430a84e888eb20140cf8474915f159434a48ab8d5e12e2452c1df094a05b2450c51311011e0e7cc8fa308463c62322c13509c518e63c18bb483b718e4322869483970c34527418f83920754425818e8227072c0ed8112913b02cc079489b8c1e192244cc17f030a077a44bcce91de10176313805c912716cc0c5488f96ce0c3452a471598da4bbc38a467b8d0a19ec324488d9f7e3ea420a8fbc911305b40ef4885807e220e289818a8f1f09f43c7418b89e2243a0c0c18b0302077a440c4f1125921fe1898cea90f7016428a8c42879b00cc03e83cd0d9121e6409863290ef13c41e590e306b921d65cc8b5f061a292a439c127005121c6858886f8b5642ca239c19f08e504460e581db022121b633e86890b75031e01a86e30db6031a2e6cc1b19a61732435cb9906122db2434c5b101fe466465183f090cf44941d1486589f213f47bb486381fe00dc6a0885890c316c463b485f8b620e8a42cc03719651ee62ac81a6899716442dd434b8aca0eca15fc4f50ab20d2c22b85c30f72132c3b58785057d018601a80611965215e016910a90a3058c09a484d8392482a425c1490296138a424d19b0781065e2468196908f01c403681de908b0f8c4be416989de05a202ec4ef00b91e9e21387a722ba117a29ac535108a3dbc2108f50908b105420b8f568a6b33247b840b7816e077a0e0c65103810fe618983f8842313e41084011802214d21a8c01106a115de0088576811f00440474841802229022ebc0110bad20f6008912c907700448654839802245422ecc0110bb11dd60088774906f00449414835802245aa419c01122fd20c600890ea8d2b004434a41df8022077a0cbc6991a61030e0f28197236d003e2d888d8800b003c00280c2905f01a412691f4905b0fa4588482b8a361ed2414c7050d724bda413c4d10aa11fd6018922e8943))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2752406c3e71729038e0718a5d07ce29d2075c0eb1019239e1f1898a8c172de45c0860b180923967e4841b1f9d1aae1a3834d20d90c16355830491c70f9c5cd484991c621247d78fb691c73f9c7ed8fb091c338b475184171d5123464958b16919b256c19348c19596120456042138026084a098c1311e41212621084151fc120e601c8ee48d1b20b44c983e71555129634286890d1a1292085c8e70ae901d62ac810a803701d4228801a904723344688ef71df51ec681c841b20911c5e2468a8880eb01d42dc45bf92422c52216cb9f16de0c2c5f640b781f63aea03ac01b016e01d428182db05821ec443683c70a72251413f844d0e2d02de13b8075803601d412b8137128a113441c88fd085a4b6473581051f3d01d600d884d0b7e032c4a2827f01a6006c066815b109a16fc8cb82570f6214e42a08447071601d4471895d05c209d4207856b07720bf441140b3816602da39ac3c70e6a0f023fac30d16b51fce5508b9d090a2e923c1c98d13e612144fd401b803616e22c8c5ed1349006e2a4801a8157103c298401b8156006c2a0843f0d6216ec2c88643128a09fc1e083c71212276c13c8025033a0b6c1608458815709dc00d86b1128a09fc12b80ab0fda150443688e50b7502ae29485410716006c35885bb128a09fc37687b110da034c0558cbb11c102ae00d89450d6244a43fa89af127621b43f98275118202ac21683b925b21e0a1ebcb7306122e8a149d2131cd5006e14983d7128a09fc00d47f3819a034c0e546f98df224a21ebc54905250d560f882e88607156c0854293852616e217fc3d70be90a4e2a68293128a1fb44a4886d06060bfc0ea82a70b7e18e442483550fe50a4e14985b891fb26844d38a6d135923064d089ab1c762672216d039020a3a32149c54d128a0a4c32483c708f229ac4d042938a9a0e2c436894504fe09dc13a80cd01a602ac1dc8453085a0594070843d1bf61e0c96c8292815702ac96c90391d1a4104007d015001d22fe4608f3b117e3d2a137c26f152e28741868aa691f700e468b48eb8ab6345a473d10f06b902f60ea80bc91cb0bfc15986ec91a707c40f389688a7b14f482a48b3a0724b647cf40ab9f363e147cf8f7901563e72457c29906162b4a433c21f0a1521263f9830f1069175e2eb840a908b165c4b04839928a21b48fc891f1d7e2464084848b02ba1eac37891b512811fce3f98a2c906b2c2c14c8ae29063034c0284823928a24ea3faca2d12d61fce14c8a288f3313e443390cc8e6b0ea424a4617803e185a365c73513551a4e0fa815c8ceb0f7c07791f48c934594349463992d626ac18789a08c53189c3fa46198a4219d230bc01d0342211a2ecc8b305fd168e6bf91708acb20c46a1447b86da0f62234c10d090e11ea1a5c3c7078211a41a5456384da22ca2b0c9591b9d0196032856114220f9c5eb456187c60fa44f7453589fa430a292c40f05f9135e7e8841b1fb10ec604490cc87070f741c1412f81c60fa4365412b894e114a032ca1518220f945ed4045808a03440324097825604ba032c0450082025c03280691b3a2b8413a828e85fb239429a842511cd0a4e81b900f19ce3fca145c68d0d0619220fcc5a31079076e2b088ae837f2c5c58c83e913490676232840c82fb20e447540e392fe21144ba4089807e234a041c33d11f9019e2138822808f09b44ab404581c636742258393037e011c022828b010635dc1e383c1119212541d8802905820b640ce404787260e5c071844b008e367450c817d00ce0f1c1e08279092a02ec97680cb08d6076c0448af303bb18443f941db837e07ec8c48af303b607540ee88fb052a0b1431941dd85ee077417041db83be0a1c18e417d87260e5c50c80e30896367403b89f512ca0f1c31489e508f205f459c8aa480cf019c034831d15e5039626b84cf1091038e6ce81bf008e0e5c1c985630112020c6bb80e30fda139c1e082fd1431038e2b181111aee020c04483931b3a06fc02381db078e0f0407281f9087e038c25a84d709be15842b2869505fa1872072c3930782076c2b180831b3a0e3410f829325d60f042b483c71aee49ec0729109100611a422986b3087a1a242924293808e36740df85631aee076c1c98397188a0f1c10f8479052636d459c8b0885fb087c17e80bb0ad222cc3f942fd843e0a4c160891705fa18648fb41db8ac60e4c1e383c103b607e4483827883b70e4c6ce8047072e31141e3847903b62c22208c41108a5158e1c98397071a36745708d3f24f60a2c50c84e70ac50a2e1c98d9d07820f1c1c68ae124f625340df8047008a257c8ca8799043e259c2b48803120e019c4aa8689087a0a2a2b1c3c708f20f045158279120e009c0ed863912c910468868411169d139e51989631611077613682371025038e1e381dd01c6242a023c393008d076e59c893e808f0b3c6ce804712960aec0df8317089611140ed828b0112020c2738d77078e0f042ec80bb0c2d0a2e2b18691129a254c570828b0b420ecc0fd883483b7252c1c68a2715c20cfc93d81da944f044462f81db83b60f1c1e08469221127d62258a1914d127965118df914a1252e166827891f300e447c48d3806e00ec76745d988962322023c393008e0b34065c94b04f1011e31882cf059a367402380830112039419389e51aee077413c80cb04da1acc01483631166) (ReplayFast.packedGroup 6 0x11a2b5c4e9075e15aa2c9c48b0a9716b417587ab04c61bc45d3827885d3152c190859283db07b417446d78a8e205236ac1e103c607944b944d5806200ec730446988d23f542788fac88d313cc27f907082171354085838b1ee9042e7bb810b1eae13541c684691cd113567bb810b1eae3dac27b8f5b09aa39a4366c0330fc2016c3ad86d3020a01f226acf7702163d5c1cb8a4b1eea3ca42d4888487df13c426a410b8722042c1c98e68821725247ba8f770d9a0fbc08585ab1352327c10b8f288d9b1b340688ed68d9b3dd47bb805f07df0e147ad410b8b723ddc0858ed71b3a39a407d83ef1eae13dc26ac4d514b51ab627b86d487df0e1c7b58d9d1cd23d6c02d810b1dae03ec0168f770b4a1ab47b083b51ee201f4366877b0dae1f3c1f88765091612f2085cd9d1cd216944328f2902163d847b58105156a3d6c1f782731e712ad62dc83871eee042c7b085591b3a39a42d2884f1ead042e7bb8d9d1cd216941db810b1ead21966ce8e6910ca00c486687070f9e3ddc2d28ab5222a3d8255ad2d9076e3d5a4a4c1051ed5042e27b80330216156c79c827312912a9e27985a914ff43cc0d34a4b94960e4c7ab4a4b9ed63ddc1cb8f750b6613c45258ed714fe1e34085875309821ae42974a4b872e16e47ba85b309e209cc79c855b2226138c3e590e921b243941fb827b1e62091410c48d5a1823c4c0d48f748c27184c46a430183aa0c04479479b82ca292a2ecc79b21b50dae8d1836b0bb111a6019846885a70e442dc41d7954a26fc4c44113817e2a9c1698ab503ae044c55cc33f12012ad61698ab3a5b2051a480c21715c10b4e4608aa7067e2b8448082d30722001c110843692030e4c00382210722097a22bc5b715c108664608ae08337066c92941cb84d60a2434489010432072a20fd079210a107c7aa412188ae0482089c09302250ca61728328955f156c88d9112955b0acc30a4aa78d061a442dd4a9d8492011254cc4fd22a5162e021858a8f2709ec15144358f26070c08f8434905313cc41492e68dcb13cc41486e4952f13cc92042b78db64482102c205043e087413582b7008d2a3e27b810a88d316ac27684690982042a543c55b0ab2407253cc65114f129fe01e80391dad29de78c8f99083a3e82428c2170089187630e840b10a129b61288a6c887710ec0ef44e38b52042a045c08b09c529ce0b7804491f33a8475d84271cc10afe28a82be91a3022447c42278a36089a38bc71711a11e262f6878919bd29b612382530035074601892ac81d7074407547f98ff22b72535c9cb13c6285c14d898294bf19f452f446f88de3f020d1c1a31e0d19ce3398d4483473f540d190b681f303e48524a698b560a8a467c5b31c110dfe017837e887710ec467422784fa018c11342298a2a08a20d1c1a3212d29767a09039083a4122253c4a722192416482826094b3119c1de44c38986452252ac05d1cf9293e8448eb91fae327c85b4a4b894a10f235fc4fb0d7d237646e8fe909ea3faa46ec4f309de13b47f64535a19a343c29a4141828223740f489dc826b28bc90989ea81d7075409a80ea943b19cc2da48dd8282237452748e9845649a2406c8e91e350f8e1f18b9707d2203246ec1f111b903ce5578acb07ca2662056c0ad01e50e7e1cf8a1c947b28f4525499180ca17b40574927924e2d9243ac5cd13920a7c1f38874924f07342f68d2a8e2f249c38b8b28890312044c8431789e20c5a4afc29915a524e607d8ed09257295449548d791d23c8a44ec287113921ae5e089f907ce2fc2132d0871d6a3f4c13290b08abb257c435431780661572092c1250299077618b81dc81df03bc91d46778c6219da460c0931b8121ce10588728aff09fc4a289388803178c20042bf882e0afa2aec5150ab911a6019818a834b069423488c0894715fc2c087b4815f02bc25188d68a4f14fc1cc852704b5045e2f6811692bf0c3c54e437b86f6257a473d2d91dc920b609985df144d1a36416868d07d220b4473868c89470fa42514a579cea39e42108e6c948b0e345224a55820a03fc72a4a47824610f2522c38b04c129060178143084e450422f48d383da234a518c22b190905a631381688c2b136430a8d7e944f138c3b990f08f631ffc3d8905093eb49d411a8689039527ce14e89cc894b19f425249efa346209c37349e58bda34fa4eac1f11a5925461c8839304c1238654c8ab906162a822cec8e11d790f6e1ec83db0cfe25421bcc3790b3a0f624e9c28923e926fe14f8bc2886f0e4c12d41178c06055c08b8436816f02dc785498b93a6280c4e581b9141525d611687bc92cf06340224965a1d24364295901318da3fba4b1c1d107be1dda397c4f10e5d257e07583de92b702344a7895984d622f21d6c02901d60eb21f1c3e313bd024e0498091812201124abc03100f1255624f928a92a7185c11e41cd839a26fa0d9c0fd036525460e484b8929b041407f8e4c87c70f8c4ee4949a5b23ca24a0c3e907ca2e32493c92711a122f6271828e917322f445c8489091a304a495cf0501f63ad2081c10314c9248660a8bb7053e285a48fc9f917460a7c5f8438387060e6248cc033007a396a26ac00b09a921fe43f8072922f254437384d900dd242e115825a8637090418d823c8c8b0a3c0e881d50c89172614886e7051e1a2434384e3024e17221f1c3e307d2)) (q (ReplayFast.packedGroup 6 0x41c2e9835708724c0c1e043a18b1a041c01c846686fb03d41b88d330b090dc62c68107083a0ffc3c287570b321622083c3710b1a17bc03581070b7a06a407a8505093e126c24e849906ca0e84555887d15822afc1d4837d190d0e862de80f50a0a12742258d2f0b0a106421f8ab0820f0ed42c381070ee21c342c480f523320b6c2d7439d870a17ba1b8c2dd01e90d7e3b583a081eb03d42be85890b1a0dc41af839d0b0a10842f7842700d6162c2f58277077216bc2c383a1220a2a62210c0f50b1a0eec1b8439d88360e721afc37101ea16341af839d877617ba1afc3710afa162427a80f50b1a0e742d7803f06be1d443ae83a10772161a1cec0f504ee16321b8c57d0b1203d42c685bd06e20e742f78d010f4a1d5c54987de873b03d42c685bd06e216242be83b70f42161a1b8c5890afa199427a80f50b1a10842f783910bca0edc2c385ab0ae103d62be858901ea16f433286070bde0e441c283930bca142402f85ea81eb162407a85af06e24b642f74371876a0dc42c340f58afa162424f875f01ea17bc1da83850b0e0e442848ca10bca30b43b440f5873a161405f849b093a12641ab84270d9e119407a475f85b201aa1b8c49f06e10e763b385ef0ebe161c1ce83b50b791d7e3b385ef093e32843b4875f072217941c2836f0a111d9e01c8e4486e332841b8877088cf1ff48aa41a588ce0692248c75703521242367c58d0b0e17bc27d84270d9d181e24d84990c0e10843d146cf820e1d9c36747fda23e0dba3efc2770b5d1f5e4078b068f4f127c24e90be8e87140431f85508e7715641e585750f961f543ae870d0e52433238cc64907221c541c587191f323e6c5388fa68e334b64820903709f2378238ace8d0dab4b64735468f8d1e342c20640279182009a19fc38b07220cfc1cb801a8d6b1ad49018ada8d6b230459f8b4d053e26d234ac48b073d1a4627c8c628a6b1e7429a468381f61ff20d5c25b10fe09820b9c17302ea06aa0c0cf25007a3eca003c007030119d600388888acb001c2b240b3800e02ca338c0071209185e00389308beb001c4a945d7800e175a2eec0070c2d025e003809683b7001c0ed41f9800e07e20bec00702f9171e00388a48b6f001c41d45a7800e22622d1c007108d0d4600383508aef001c2bb4591800e21022c7c007107911fe00388368877001c34a41df800e077a0d2c007087500460038289002104360d2847f021a2fa42458be48af3122c0f385ad22724892112c423044915760f5867084cb412c85a82650c4e42c2258c015004a0c6221bc015086d11861878dfe85db1d243a287330e722dfc17644578c0a25521cfc7ab0de21ea439c839f244910de0128958863325d42ee408b863208ac34483c5052a0c4404543f7891632f21ebc54d16610e7e655921e8683111c207433f8b2a49ec33a433d954e48b48cc42ff89ee1c6429542ad8b52246a155d0e921b20fda145c66518610896210810a83cb091c8d141ad89f61c52030c4850c9e06540f2874b0dea1d0c0d681af23e6118408e8060844708b445e4147828e37b451f830b1499051e1eb8a668227157451e8a6082231b544d7839e800f051c1118111000e088421b81128447085c089c6910d060cfc4608112828f0e44088c111017e15e2088c223028e024c19f82ad0d221a0c08885290b6e2402111c2cd067e088c97582cf0555088e13c82cd028e024c10b81110a521a44341833f08ad051e0888529000e088419f825f003644ec57041138b762b82088c147000e08940898223059a09dc088827115721694160834105160b6c19e84f705fd0a2e08882cd18f60a2c63e4341859a354c1458d54867b33846c88e4300ce35e2111c223017e0ab619f80ca855712c4111428b800e0cf419f82e50cc229b4574895f1339044e16c82cf0226044416180070d221a0c19e833f156633cc67b82e50b761982112c147044a0a2c16f92d91a350a2e112828b05b2346a145ce3d044a0b0c6ba800704420cf419f820d059e09646c6828b05ca2bd45748af7118222bc2c84225828e168c68d8cff0e06045466d858f007208946308e3c844b001c68d8c2504420cf42f182c505a235d412c8d8d02360b941558225055a2a0c5748af70506171c0d483411ab5168e66d81470b1e001c1388e371ac217d438e875922060b6c71e458f992a15e608982770445143e2ad8a8e89c314842d1445f840e1bb42cb8615126d0a16261839111b9037607d81051e1101ee19c860500f5028e2dc89a880ab13d42e2802f08be440c6c786630cbe1d443a987a70fbe078408a89e70326214c2e2811b0406109c01e834701ba0cc42ad87b500aa15e428784e080ab015405186b481bb181419c81550236080c01e83470e7a1cfc39d87330fca070c3eb8c0d195e037428785a70aaa0a142c748d18b521dba44ec0fb128522162ad88648d7f27e44f889d7143625da2bcc5790fd632ba22fc6bf08bd21962d88a8e905b093c022482b869220aa40ac7831332120c50544d589aa3c7c0178e728caf1364337823e88271a1c1dc8dbb0825139601389e514dd066e32b819a86f713dc88a402180420dea104c4e504111dd6089877483db121c0f6477b86ae23420a0c8d3028101b6036889c83e707cc46089d48417082c416437b80260dea318c631144d184e18689128413136430940478412) (ReplayFast.packedGroup 6 0x1ffc02d810501bd01c600f881f06a600ac1c8807124260e2c81b87ff1036033e27c904080e301c473540bd825e038a04bc8c1020501c69098e8c805700ac03880cf012e04cc29883bb1169025e00f881f00560b82038c01f06a6207c38c402b803e0d4c40f871904ea007c89e802b0a9e2572015c521003e09048ee8207001e207c00b84df0ba61e1c3bb839114ee14f47a987c30b622972007c12d06a635bc038812d038e207c007802b05ea075405e809705c102f6038812d103e057c05e8123001e0bd40158221029e0b841538103123e058c14d816116e1058e5b08b8515420f3c5d2416185360a7c4e1414f80160e4417082b90bbe37da096c00f05ea00ac17b812d048e0b82096c2f702be02f4091800f00560bd429085510a060b82091c0710a4215348fa823f02d6054c22940bd801e00ac03882f50a42081c2a7854323ea08fc0b5816305f60bdc170821d040a09dc3de8631017a1a1c2f08391033a0f1a067c479072222fa007c39105ea00ac0388207001e05ac40f83530e3203344188164801f0bd403881d5038e073c067881f06a616dc00790f104ea1c62007c2f5038e01c4067867f039e16dc144815f02da04b41a9881f005614a431f84531ade12e438c83b911661c5408286bf0a7a29dc96c800e819f033c280863f05ee0bd4091845f2345048e1158170819f058c038820702c2076c1568123019e148431d85e302be01c40ea814f0a5243c411e854d12da34ac4ec862d0c061fa421986eb03ae362c5b242ad84ea048e0af812305ea1c620edc5010c76057c0f286b108a5058617d843b0a42081c07a856703b6058c03881610052033405e416185f610ec290820701ea159c0158161055a093441842ad840e148417d843b01ea159c03881d50a45058603881d5048e148a091c24d008900ae2908071024647d40af82f500560e2c0ea81c723be1dd41c8823f02a60f048918411078d00ae091816105ea01c41c88521047e0bdc0b582ad009a13448bd84eb00560b8c1b5c36b1f323e847ca855f06b90dae86692d90e06408c412903a855b048c0b08049009a00541c8807123ea14841c5927b05ea08fc10382f706d609e44e982ac82c307540e381cf0b09048e1268247024601c417a82070e320124066802882bf0bd429086c1048e073c0e3824d02be19c42a681611182075410384810bc614043db84df0ba6204c38c827523ba0b742268391098a02bc3ff44c58a7a29742d889ed07c61a343058109097d120617a85210d82091c0e781c7049a057c338854d118207540bf800b0716151c22683910f6e49ec26f82e11a7a37dc05787b088e30564878408b98b62e845f88b19060e0c3c532808b16a627da21ac03f123110c601e803b14c510be2078c8518e90ff6352869f18290df69608516823304642384345969e2f12198c783102a1234240418f831e0a52156c34b0aed07de2c681f684fb13f427a8fe484e73c2c01b90b90f3a1c1435c90bb0b5613e453f42678326070c39f83308123177411f405f8b560ff2005cf4100163cec1c8800b00be3cea005cf490b62002c76680911e6609cc13340918122099e96c8f1881230ab472e8f4909ee156c2ba87cb21d202447a38a8f21ca09ec13e882f1e5502467a4855b09ee0d5c294826709c616e412290e5012209ec57042ad806622147a4400b855a3d1c005838b1e79002e7a4800b1cba016c07e8039017e0d5c27b915510ca1a8c1e3891d0ea21d5426084790d6e1f3c96584c50979002e1568f47007202fc1ab8cb71e9213dc07f86ad1e661e34547891d0ca649243a8875b0eaa130426485550aae0f24005809b0d6e1b743e7838f1006031425e8f3d1e86079c34e8375085e0df42188434855b3d2486b87550f9e1d3c7998271143e3c62133cf3b0b523cac28a826711023b32133cf3b1e560ab478c85a904e61e3c799405f80be0e4c72e405f8b723d247a38f41020a01dc2d9826701460d14766805f070a3cf21a2c9f71e8e13b41dd83b7068a3d1479f89951e66123424188108b3300e4019803f1c910ade07e84f9042a2004385800b056d163651d830f0fe907de0fb8b888b130f9408943ffa4720ffa2c3c7d7134d16162d386748afb105c4994571949205c2291d0f123e9142611a81dc893f265c50b81b5141112760188d488937041449c449988da2962154c2a90421124627d8e6285f326fc4db42f385e60be412b447b8e1e1af21d5c3ab08f5119e8568fd7209e3da483989031d7105ce4a2827f0dd9056613d81590ee501ae035817280f701ac03d405580d6015221ac06b086910e60358ca8884301ac95d441980d649521ffc06b0df5070e03581c2874b01ac36243a180d61bf21cec06b0cf10df603587be86e301ac3dd436f8b4608fa1b0c5970c2a148c00d435f9e0e16ac7844107860243c427040f58a02163c274406b80d60e2c083406b80d614241ce835f01ea16bc1d285e481eb0b6c07a435f8bd601ac1c68508820f1424035c1070bde01ac1af83970bca0dbc35b8751182e1f7a1afc1070bde17ac01987a70d6e1d441ae84f70b11041e035835f072a1794083836e86bf01ac2f587a7020f0edc3b0858906be161a035c10700d64b642d7406b81ea0d8416f806a86c316340838039093612642c483710b7a108c248836086e316241be85e50742142407a83710b0a))) (q (q (ReplayFast.packedGroup 6 0x39493d83971a660e4441885d504fe039a075c501118209fc009838b019e03942ea927b1a6618fc10d82df01cf03ac0b883de81cb0eac36b40cf8026085c07a8d3307221534460863f0a0209e416880bf019a034c0de844d0bf60f8406786ab11662724089814703ee1734137829f053a039c44740cf8026085c07a8279019a0b4406985010c7e06f42fd83e1089a0e5c1c8854d07162304294887501ca033c08292d905f616c47d341bd872e004c07a82d1078a085c13c80d3019a0b742a6838b118209fc31f85010d6617ec15e81f9232e056c11690fa81eb0e4407a8275078103d607a80130a7e0e5c2a6863f0a02466c48381bd14421acc2c741bd85a20f1207ac39105d902c62188f1a802734cc14b82db016214e4460827f09be0e5c1c885d505a20d8407a8697003608841c582390c7e14a400980cf066a06f48368ea120ba409c83981db00b60d0c15484f90af607420dec2751299033e0728f99207240dc067881a80274b640588539118209fc26f83970722175416885d10b9e006c270833306020cfc1c582390c7e14041b582e3047e176c0098053057a05bc13a83b30b4e06f41e1835506690f0e0728fa70c921a8a1b5c5d5072208e41cb88c10c7e0f0c0728fa7006613dc1b543c3866a0d0c1aac10501fe09d4724434384ea2f3a19ac6390cde1b2a0decf9f08ce3c7c7e884f7037a387203ad06700ea3eb2176c275078d02c62808173016216ea11cc3970c7e14042fd8239052e0b4417642ef87ca2c5a0d0c5a702920682176c4d900360d84083c86d020d0af6697845319961e6a149cc3700fd070e75081751e9d06f616e92d91a8d039607281b787223a32072c0e50c7e14040db841d05b60a4a0dbcd2f1d29039600582df0da9033e27f80ce8117039413c408381862e840458083118227dc53288c3085e2d4a045c0830a6e022a041c1bd17e20bb43a587af010623044fb8ab703c62fac2578479036d020e2268082837b14dc041c08305de2fc2041ca65037a2f8419a8ab711821a9417687490e961f94041862f0a5211f20decab7088e29940de8bf105da1d2c3d78bf3057a10fc5f54083918227dc55b81e308720c4c5b881550106070a0dec1bd08822faa177c1bd08962faa0decbf3156e06f41fb42ed8d4a23044fb8ab703c60d0a0dec8c113ee12a405782990d6a009c93d838d222d06de5f588c10afe12cc05781b717ce0ea40778379077a0f0c025836308e906de46089f706aa2fca045c8c10115036e0c9826719560ffa041cba1036e06f44fb80d90d6a036c5df8b8f24d208848ee8263042e08b42d084b101aa0b8c2bf82ed060e022c4618083125a0b84153844917e64a8c5f082ef0e790bb617687e717e511f63a589f703de0cd410b843908fa2dc424081c302ae2f845188b648903036406d86b511d22efa23ec7490e66348c947443983262e3a217c57f060e0c3c0618bf1088649343f1826d091d10b621782fc840707f41018f96883342ec7858fd90f72426a0b6c1550871030e59688c1135210b451981e916322c245458afb0d3e04fc2468d97032619440b691b50186076c13186ef060e2bcc57091dd0c222c4c06d8418885b2a2c451889f15f61134592869316590d5623e835487af37cc07d835e828f23840a388c111be251c10b83d718b61204216849d091622e45d2830b16e912760f19157053e2e9434a8b84890311340a344618c1a178217cd1b7227246ea0ebc2f903ad117e1a885fa886722f457042f985f228d2208c9b116760a644e843fda4f62f1a1e8d24f0ac649320e5c1cb249909061e88fed07fa04dc12043fd87fa0e4c84243fd872e042c01e90c3071a42ec849851311250f461e88389072a424c8618c5d21750f4696c9084879f00c497384a11c161c0c1868c68873f13e470a437f9cb6109c73c4017802e2a9214bc63f099a1d0a0a2c30f02aa0a5c0a2855d251e0dfc1e8434b9fae4b6483942ab8ab64b5415587ca85f7284c4bf89df121e271a17bc01313e9088e009822283ff07fc41542f580721ab2044c77b01110ae635483fc855b00fc24e41e58a060792144c1eb08c1008600f802084131344104424185b20b6c085423d927a15aa100c201155d08d62788d1080e30b3403840a5939216240524205889a01120edc123128a26ac0ed8b2702a620d20edcb2f15fa2a3445488a702461694349412396562c2c14f88c11355020e2fb85f90f6d011e27e84f92175010e7fc862320b9006683692d91fa1005e566830f144500560268043009e012400c8017002a004c49682cf008e0f14041827901ca276c65c8a4524f5020e13088c10a9e15c413c8547122a07ec35980e50e6a0ecc1a586d700da020c2e34047809201341678013003200544968043009e04dc460827904c6073c00d85b9227a15242a08123008e47d20e7c111004e29bc0b5816d150a2a2c14f898482db12348a5416b933e2be414f8afa82c708ac1e24161878e10441e0415f8a7224ba0a7c14f007e00dc77a414f90723eb2099c5990d0239b40168ee081730e4c22587348113022477080351e3502d605a80b903bd04be73b92131d4d04b61cf815c82071a3409f80bc801b045486c82e500ae003411440e38126465206fc1f302122a8a038c2350409011e69d80468057002c00f881f06a600ac1c88071086239ac7cc838b1f36) (ReplayFast.packedGroup 6 0x370c2dc84e480eb3aec8458fd9152e42e2008c80508e50036001800d00220b748064011859e0e4416c839300223e7c7ec8fd51ce60b2c28a8f9705ca49cc86c87c1260e3f5a008c39100220b7485c401187260b3c27982dd20a20f3c75d400d859e0b0c0018391009e01d400688c104ea04a416c858b04ba16e4219400d85b20e4410183bb076e01e4006904d201640c4855909705ca105c090400d802200347f8902d20660afc81440119fea412482782bf208d00362778627001a401c0549004801b189c277800d00221f6c332857d215901e61019009209642c4817827d215242cc84a85150b8a0d3441085590e3d01d6001839105b201d47cf8fd51efe01747cb4075872201d400080371de23bac7768f0705ca43bc388822880eb13f41c890cd0e0a1ae403a90311fe205a4812407585b20e4403a839300f101d627e90cd0e161b44381811504060e4c03a8385186e0a4c03e81e900f6029c80588212155029e26e862880f7171427e90cd0e06045486c86b71fea41147789049209a382c0ff83fb18da160c361811f0c42189432a86a080f30e44027838500f23adc52a8e9280f313f4866870b0da230dc03f816f1bf501d67498e7d1d1239cc1948eb280d7456c22f4043813e491425540118b8a00342f8400380060e2c003c5b913d6004477a800720e2010c061821708d1010e0618043042e3eb2021c27b02761c1c38287210d720a8c42a852f0a6603ec7fc850d0c3e3a8411589e9207202542e64007800e032c008d07304ea405c2ad80071f5a27ac3e14007842e04b2001c01103f2004400188c115c2001c1cb8ea10c8e004c8a390750022000c03582cd064e3eb417191530e06436408a804323ea08e41098f4e80d7001c18a8007072e3a840c48f4f005e05bc82e805b0c8e004c8a39075060e14a48398011000645c47fc82cd0a363eb40ed81d907e60a0c14c8b0d15d2198c32f807a800f0e5c00d8011000647d400e8ea10b4a41cc0099075000e133c2818fad197200c454c87070f9e01d2003c013228e006c008800310da13848b885211d42417402d85a520e6230413f82b309d2154c46c85751f5a001c3e940118022085c1cb8fad20ba41c423481f7092d001e36880068023085c839905d1d42016c7d684f9002203ec4004011a0e63eb427c8ea10062433438387cf0e121f6438190e90e1a07f41cc854d20ba016c00188c11b3e3bd413a90170ab6004c83a80110cbe1994331806b0502249c0eb80790bd22d9203cc61f069217cc380851906e21ea437784ad13fe3454227896c802341d48398275202e156c27c8ea10062433438387cf0e0643a42b98ddd053a01aa001c003059a000c82e80111d42016c16c82771dea3a8407d913f207209ec0e180790d9243a41389017095641ca008c0030022087c13881f9010b0114042884b008a2444042c28f08e219bc1a94011842e000a003c27725fa3bd2001d05d1f5a0044001816f000e41c454b80951d41001e0088fad04f641740de80072072092c12a8ff91d42016446340079f5a00440de8003010a05bc003905d060e029c9208ea0814f3eb40de827b118209fc020824d1ff210dc28d806302b60764059803b03063d3a035c275202e14ac8338275202e0ee4145906e800700447d6827b20ba41cc27c8003207201ac54e82551ff241c44f58c8c80d74174750839922a6092c3818c8b1ff1000e1838fad20e613e4008800704f6417413a9017249a156c173806b1d42029c1268ff90a36018c113800303b1029e8398275202e156c96a907080d741cc13a90170ab60c1c7d684f9017e41741a48d9f00ee00c402d915303a22004130870303d203dc2a780a700d609ba008c007017e3eb482e83491b3e086c81c8011008a3a84018805b073241cc27c9153024e4bfc0e8870301ee04047a7801504ea0b0c80b8dfb204e156c053906d055201ac1848a84802300446ce801101860e5c4f54075874631e403a421b84360b3c7a7421b92ce3a84839905d1f5a13e48a987050d724c3c838801320ea09ec38190d918da3fe408a821b0c8e0c9c11cc2e305e2214c813421b92ce0046750907320ba3eb427c91530e161b4402d8031224d001e7d6927b1dea053c00883c7078209e4884846b20e649ec13d905d11824664381870b21b21b446368ff900da001c125824920e227ac4148ea0800f417400393131d41001e003804480233eb477a905d00223a8402d80fb037a2002008c011072e07e62dc812d93d6030a008c0111f5a40e40a78ef520ba04b483884690f3a07de38286b913d64bda096c27b118206f486687030e1643643688c6d1ff209341158ea100b603ec4ab816f139100467d6814f24f6417430f812d1f5a053c460827f03ee14ec2a184bb0a360f0413c808b100643347fc91092336183c83687030022115432c878120ea17841c082c31e9d07de7d68ef503fa0d24460854f0a76448c2a19073078209e453780c309f246648cd856d0b8106f627c9072825b417465a9070824f200402d838b20b902ce13d88c104fe3eb47fc903904ae0e3c82e8c6d0e2643643958703256a3d3c00a80b30b3e409c410906c8227079c09640f588222cdc4f98411170d03ae33981968167049c43980b31179039e15690cc81cb26941778b0e819f00cc432401385ba03ac31f8501118209fc009838b019e)) (q (ReplayFast.packedGroup 6 0x3a4c75d8e6100ce3a22039c1db028224fc59c80e10f122c32038cb9b13c60f945d840698926499a01bca7b0836109c7b1402d806e00b473940478b7216940388069013201746ce8013008e3f5c7e98e731fb2437c1d187d30db61d642488683021d011e2dc80990026367402e92d9008e085438586db00e6043c0d480c5016e10940634073813201742dc8013008e085438387cf00d216948599115212a0264039807125d609e204cc11f25b2047c13a8071240616947eb8f8b09ee444c3e987590242011404c810682433f5c27b87e11ce5047e1698002821f01c42dc8003072a003426a80690b4a3d9478f8f690f32042a034c069021e0eec03f4069821e01a42dc85a500ba004c96c8037008e000c00690cd1ed21c1c3e79115076a3d72087c06900e23c7c0068357021e01cc065410f80d201c478f800d1fae367413a83b91f160d5c2ad85a5078209dc4278e72820f061c78f40699b3a01a204cc5b9072a3e2c7eb855b000600f42d28a8e80d304dc2d2806904ee09d426a83bb0772000c03f8fd71f122a3a034c5b900ba01c400980691d723f5c85d92d90a2e000c38583b50db6426406e885880d301c486385b9002601cc02e85a500d2000c1da8419020e069c8cc85530ab21c2c75786db10ae026465c410789ea01c4863805d0b4a39cc44e8fc680d316e4009807100e601742d2835725b20f047ec842711f623ac2a980691f1501567ec8e731e3e3e5c213805480ff4b64001407380e601c603885b880e716e41c885b9072e004c8a3814f000609ec2d2835d0eb61c9496c8bcf054501c616683910a0614e42a68073072e006c8b88aad02e601c2039c5390b2e0e5c1668391003601c62a682710582041a034c0bb197101760968217021e0b3428182d900ba091c290807301c647dc03483530cae2444038847080e7004c785805d048e0b6476885031ca6047c7818ef100fe290477e821d00e6434c038820b0db1017602e80131e15017603f805d1de20b647688eeb0dbe0b04776411f85b23b4403f84fb1c3a017602e82d902590176768812d023e048416a811f0242004c783812d0a0e017430f816f00fe3bc418681751ca6038c775838d1dfa1b8420e8d2f1e050486096805d00fe3c2c21381211de2225c0ba82531ca5048603f824f04a2090c7298f07062e3baa08fc12d14e6394c0ba8126821f16e41af80c280bb048402e8013023e0b54320810f03b5047e02e80131e0e04840b7807f1de2047c0718eeb0a2a45bc3e090d9071a3bf431182e505923bb208fc05d00263c1c772807f06ae053c2788121219a01fc0098f070e0a1ae4963815a80bb04841cb812102de0174416811e821f01fc1ab814f1dca3c1c124810e80bb3c1c03f8f0b024205bc778815d1dca038c775816900ba1f1c776875922060b1c768415d80fe1cdc0adc38d1df90486090812d91ce01fa090c2cd1ca63bc40ba82d91da1047e03f8357029e3b947838a9d021f382c775407f801a3bd4768810f00260e4c7838e5302423b9408f8efd00b601fa090cef51da2043c1c28efd0726394c0098f071e120b3477881430da61f24987410f9dea043c0908ee50726394c1c883851dfa0b347858f0709de3bc444b832a824f0b3477841219dea0e447838121001a3b42090cef5021e1e7438286b909e614a408f8efd06be4bda08fc3851de901fe77a810f0f3a1c2c368807f02ea0b44778410f805e0e4c72941038ca2065a080c58121f903de28985151fed02e64418fba812733fc1078497006e3be203ace8f07963a4200cc451073221442288399008a480c003861f00ea006484490b70e6e3f5a00cc399008a021c049827f25b23eec7ea8a2f0a2614cc39787ef0f8a00f40a787cf1e3e03341bd859f1f8e00641dc8415171501d61cc8451008a021c049827f0896001c512807507924b64517808301ee11744a780b91fd23c9447b859f1f963f741d48415092a3f8a05cc3c90c3e14cc3e087c70f8a1adc3ac87cf06ba438c05c8f1d1f8604a41bd888d07723ee207bc45108960e64049800725b228bc080407588a20e6400392d9145e03dc2258093015e0114043808d00ee040c517844b088a3c9405e83eb03ba30d403a40f7808a024c22592d9015e289403b861f0a661f1c3e287590f9e0d743e6878d01ee3c747e18ee306f6350c7dc81290772223207bc0010c3e14cc3e086b7089602f4289837502ae01d605e814107c605dc37487490f5a01943468c6702ba01d2003c451073201149018399000e27ac07b844b01260f8c05e8083008a085c032868d091a360403a81131282274203ac27f00ea27fa07bd27b08960e6404989eb00ee11140a0896d13fe27640ab810f01ee05da087c96d01061ba43d681ed039903de2288399012609fc02280f708a20e64049844b000e27ac080c083020649ec4b6813f03ad03de174834e815313f41cf407594ea0c1c5be830f00ea08ac6078cf10cee02a2068c9d10336281a059cabd14a502a63f1848e814f0dfc736407ba19e1f847254079829a37ec523845280eb085c061404f918229ba006c2cf000600341c882dd0726081c09b82d900ea013c2dc810f12a209e413181ce809f0b6402783b7077637ec109819f07760e141c985b912a2030c13280d10662009c537829f091a2a1203ac00305b20e4416e8385072605bc460845100ea) (ReplayFast.packedGroup 6 0x3540ea816b063a0cdc32880a50222099c059815515de1104578407380e609c4039821d043e477416c827705b60b0405a843705221b9c45e864508120e446b840b58a7602d4306844b060243c434384610722243205ac15908e21864308830080e702d4161810d04ea02d416280b5021a47741cb827b0722112c26980b1088a052c1dc83c300e5052e2928026806f00dc001410da3f6134c086844f0293013c061816b014a02cc0a2caa904b90436269804f016a09e413184d301860294269816b032619441cf82a7065a032639f86f508ee009a05ac0b500260b8205ac01308a202d413a80150192009400f81dd227a150c2e440c9802a053205ac27904c604dc2698451039d029617d829f1509024685585ab215901ce00192d91fae3e2c17f8fc680d30cec06c83a0803716e4007c391072e006c2a68539088e01a4039800f087e0e2c436843d03f60dbc24c809080e70e441cb801b087e0e2c2a08539004244342538b4f1a7a177c1bf83af047a0ef403681fb034901a61c8843f0716111c2a08539088a0084034910d094e2d3c1bf85df047a09d44014069814a011a010c5b924060cfc00980210a82057c1c583aa804316540108d9d05a601a41668831075a02c418380b52406113402382b50e6a190c13a8a5f0812043424a8073020a106205ac5b90a9a014c19f40738b4a3b0c73a83031d0901a602485b880a7191c2a68327059a02d41c88397060e0124294883100a6054c4228453080e043403940538576014c05a83910a72191c2a68667119a07ec30b84990be9014e323854d05760e4400982cd098602d42a08539072e012402385a50b2a165c0b9883100d247d4029801f0192114c0fd82090be9032616684a9087e103424983f701920514082880111ad05160538ec51cca318475240c98162089440690cd0e161df41f881051d52109472f40698d0e1a2419388ef0d76233418281c700d211ca05ac541002602d415d834c816b191c2a683270716199c1a24049859e15341cb8391003614e405a80490d62084c40e4049872202d4024854d072e006c1c585390a92084c1c88161047d012605a838b0a920124064867d00f103262a683970722006c29c9129047647d40b38d3b0996057a05ac1890a9a03241cb8391003614840a4814b0e5a169c0c2817f07820f1c05a846b034103262a68189072e0e4400d85210a82032433f867d009205240a2872d04ea43c20a2c54d072e0e440c4801b05861382064d12904762ab426582e2807f00e401f8ee880fb0ab410581ef0656081c194815d02d2117c15f82890e921ccc66186e902aa07ac35287eb0c0a0ce40bc817b019218ac0a2811b00b200bc28a84ef0b8a01f4364811509461ed41578655073905a6226816d040e057435282ad0fd61e5410581ef0c0a111c59c862b02d20a2c20b8816855b082c0f782070e9a0574288828902da113415f41ef840e0c2c0ae41e983de07a2058c435055a02c224ec0551fad03e607c902085372a6c5528a2305362b32248c5b910de030a08fc8c1023d01ce460807280e3230403840d191820342008c93d002103d646080f481cb230407240a591820292247c8c110e91206460892687a324f41e8416b918205aa0e7c8c1039d057e49e815e875724f41d540df9182037a23ec8c1093d02b646080ac88eb23042c3447391821a3a088c8c10221028e46080a288d324f436b4467918213920ebc8c103ad0c1649e830488bf2304535445991822642079c8c101e50f8e46083e288ab24f447f44499182262a21cc8c110d501b6460806c839b23040e64433927a258a1d6c93d075902f646080bc886324f4252442f9182248220cc8c111f9104646086ca8663230419843ff918218e2032c8c100c906fe46081be87f3230434640af918202ba1fbc8c112750fce46088ca87d724f423a43cf927a226a1e1c8c110110e8e49e881282132304084439f918228aa1c7c93d0b3d0e06460866c86ff24f4402437b9182441a1bac8c10cc10db64608b6486d723044e44361918225b21afc8c113fd0d5649e83f886a72304695434f927a0db21a6c93d08b10d0e46089ec82cb24f40b241fb918207ea19ac8c112ed0cce460897e865723044214329918220fa014c93d00510c5e460899a861b23044ce42fb91822612178c8c113410bbe46089d085db23044e742e991822732173c8c1133d0b96460897085c724f427442df9182261a16ac8c113650b2e46089b8858f23044d142bf9182260a15ec8c1141d0aa646089fc852f2304500429391822632147c8c113490a2e46089fa850723044e1427f918227e213ec8c113ad09be4608a0c84cb23044ef425d9182269a12ac8c112d5093646089bc848f23044be4239918225e2114c8c112dd089e4608980843723044d6420b9182272a103c8c1142d07fe460898883fb23044ca41f7918225a20f6c8c1132d07a6460899283b3230450941d19182271a0e1c8c1142906f646089ba834f23044b9419f918227720cbc8c113c1060e460898e82ef23044cc416d918228420b4c8c11405057646089e282b723045024141918225ea096c8c11411049e2f688f08243140c2a8411f92fe04fc4ca410f8b560e8a031c2e500c608a2083c5b9018503862f68603097d031e26087c2816f0ed47484099867205b2033d2d91ce60b3416d82d90582)))) (q (q (q (ReplayFast.packedGroup 6 0xe4400d83c707820e2c039927b04f2241c1318148803709d41c880130042000c023804900363f5a024c39100fd006e7398fd91f16006c7e9404787220084001801309860e2c1dc92d9069639cc7dd8f8b1f8e00cc02d82ff0a1e0a7452d40218722004c261838b00420ee4023804925b216c480a87c2809316c47c485750f961d740248fa91f0e30ac7d540498b62033c5478e6f1ce20f2c3944047898601247da8e771f863e447e6810500b60f2c1e640218722004c261838b0042011c024d2d91d4e206c83140478722004c261838b1f6a39dc3668fc280430e4401083910026130c96c838b0722004c0248053008e0ef2029cea910364192024cea510364182023c0cd002a0e44009885f0cca1f543e8870d0fb2454c74086091cf6011c2ce81291bf603042368029030a168a023c76d05863a1a010c00f0b62004c26180211cda3ec47db81050cca070a010c5b100421d543e791131f26217c7c640218fc2295c1ac401b8cca074a007c5b9072e003c226805301be004c18385490a52011c010801b240601241c8844701ca0f1c4648de9104601c407e819f02da0aa407082bc80a70e4402940c1888e352a029c00f00920e5c426801300360f0429c85410042030489491df1006466c52f81130566014a089c01b0042003c0248397109a03048ef88030026113402392030a620392029c00f089a1524023802124063afc20883e50b7d003e029854902a6003a06bc12d1672035c0ae811305d104b6176819b02b503ce14b8197025a0fd423e401b8b720e5c00d40c1a40601ca00dc5b90a920084023801b0a520c1c9018163089a037c22380e500e22c7c58381db01c22ca2038c0df00e21e242438b39018101c60388dab01e5058e00d80530b71006e269801a801f003c229401b82c6006c0a9d20302a601ca0b1c5b90092480c039884d04ea477a00dc01b08a5036e32880da82a30cf483141078b4e0fcc2c240c1975e2f640cb409f84c20f0a042c54f00d501ee7d3807b124a1304547407b8072248a01ac03500f640fc7cc90410006100c393407b806a002c8208271201e01ec12282531fe60aac81f407b800616c4138900f008a01ac039838d23ba40dc1a4807b207e16e4289844d068602bc27682010bce0b6c821407b8a06021203ac27b00e500d61c9800b9d263a6c04f8e990b5202dc138807b1d1a0e440058e9b1d3216a405b400b9cfe03040058e9700f63a3403a8e91020e1f4c36d8035076e392a01ac1a9006a4b4a03ac075020f041c16d8e9c820f3a6c005885f1d2d01d61cd807b1d1a1f2c3ae8e41070a01d205bc261020d027e03d81b6801701ec74680b700f63a341dd8e4b1d36027c16d800a813f0f54735400b80f63a341dd800b1cd6392c03d8e8d1d360f5405b400b85b2027c005807b1d1a3a6c74e84f51c9600d41da8e910c9216c44a1409f80f60eec746407b9d360d5c38a809f04e201ea04fc35704ee1c5203dce8d1c9639fc27b809f09561c743ac807a813f027c74e80131d32392c73f8e8d02a216ac17a41519cfe392c746855b00720a74547409f813e002c16c8714813f392c73f809f0ab63a34213910311f6216c3a890e9053a12aa060c2d9001501a61dd805c8087122c8ab87ab0fba1bc43d487390f660fa434e83370cd64a940c992250ca20bac06086690b8a054403480430749035e0ff8aa307ca0fa454f80211549010e06b8042804b009420941618a0a34ba084c4cf0211007600e82f6803f007c111412380d6048a0afc2411d9105660b88072829b0cdc133414b8626058a093c06b08cd043602d92fe8213137c1d540df821207cc0f480de81e3103c2b040e986860c3c05e40d58026098205ac38d24f5029624890b0811f113451b4073816a08640398adf15ae0c5c03581db089a28a40238105087e1fe2039c0b5011e0dec10c888b110e0c5c052807324460f940108ad8816b01cc05280d5016a0a6458640d5816a0a740618299112a224406a847524460f940108afe81ab11340c98651016a01ac0ed8299145a03541fb40b5814a0bc403581db0d4a023c03980e9016a03b63f88103051d02d603581db0e7202d495285fd0c0a0a9c476830c81d3029404782f100d6076c12a8d97051d035634c8126816b194419d873906e20a0490f40a595022a1414c82fa811f2c345728299043501ce57c8ad505320b9a035c4d3043201ac16684d300d6030c0398647143101ce1c8806b09a61144167839f01863064052813f004d01ae03580b50c6a18f41a8808f0b360e8a035c4d300d601cc3438451073e035414840c9814a030a035c0c9016a17e42e886870d0a1974035826d21e203a407688f30602077416480d304f1032605a86870c9611442f184d30cb60e8c11b80f121e207240648833115503c6269845100e60e7c06ac04504c6030c0e78c4502ea37ca064c027009e1be41cf40b588a201cc064821f0c6602d410e80f1021a1abc06a410d8c6619ec47a826d079d0356269816b00e618cc05a80c9043a0354078c509004a258206ac4d3018602940c980b521a6035406180a5009e1a6c1cf80270e2e24a409f84da81ab49ec1e140c989a601cc06180b5073e013c319867b02d60294088819301aa43c413180c9243d035626980c301da03c40be86af0786164c0a240b589a60e7c039804f0c660a4414a80c304c6) (ReplayFast.packedGroup 6 0x3e443c78f8280f301fc01e8f1705563c52033c1811fd2143c7c74001944a4b64167827510ba03dc03384630f82000479a803b21b235ec7964041849e09240c683c1059e2894183808900824b6486689eb0e161c1c38286db0e421f3c35c806721063be425e80ff10d20a9466780c480cf03dc2974041811200645128a2f04f2022c05d80410eb61f241ae8f7b10aa3eca020c0890d8e1c940208f811f8231b413d8cb8808301047e18f7d11a23ea2020c8831dc23ed47bd80ff08f604b4152832f02f500ce03392d91fb23dfc0d68fba805f003c001838d00663eec01780131faa28bc4414033806639cc01782dd20b500be0208397145e00ba020c0410b163f42020cfd90b8601e404080411fa63f5c33280a5072e3f52052c08100f23f64294840080830e347dd818709f60d1c0208dd907720e5c7e88fd71f8e32ec7ea85c3126a15641018bca810301e48a284d6805f00bc03cc00f000500be01780792176109c0414079805e00f403c807f83162a3a017cf69005e09dc02e80390a1e09c479b402f9ed2042c78f8079005e017403f9213014a04ea03fc4bd10321f52017c02f1e3d01e61cb8f67007a42e427d91030eb61c3403c90cd1fa901e61cb90b91ece440c3aa87cf216e13ec8898271203d012e2329303033a137c040402f801e01fa011cc45016d0086332803b06fa131c348400f8722003c01080c30046049c611402385a200ba010c02f05a209dc1c883630726096c00783b70776012c0108083032e21c4117822d07d61fcc14f8330804300bc1898321018209dc1c8839304b6088400783b70776008c010815304ea076403c402390e2008c61140c1859e00ba052c5ed0a5901e67ec90bb150e1f0a023c0c1037e03241978078805f0e4413b800f07762544052804f00a612340134023884a3062007c391076e011c07783dd034a011c02583bb076e09dc13a8023072603bc1ee800f036e02bc13d836304b6007c167822f07d603e40178489090605c2017c3b704ee09d401180ef04f60eec023839307ba003c16780f9039a0c1c59c802f02da041476140ef870a0edc13b8047072601cc130825b060e03bc05781b7031236ac0e640ef80e60de4077831b07f9011e1c9802304ee011c3988a2f0b6616c46f984fd0361011e13b804703a611340108083013f04fc0c7404784ee04641dd83b704ea027c485825b0442020c0a98020805f0edc1dd8047005d04661dd83b704ee09d4011809f059e01cc13d80c301f31cc451785b30b6203e460c409f84c202dc039804f00a6233c2d985b104f6121485288072041008e13b83b70776004c1c98385013e112c1ed82d102c2254405b8119119e008c198409f870a0e4c0098277076e0eec1688951016e003c04f81bd119e321c82b41b190360e148484163872e00520aec1cf02fd03a607481cc81d74a948da82a71c4901b606088e302b90086061825b0442020c05b80bf0042242c1838321063e04440f2806d091a06c437986f10dea1f943a387f70fce03ac0b1406d819201b4309807883df17b41b98d8102c50086190831f06260444010415386420c7c0f2813f019e0dcc0a983bf019107ae7398eb71cc21b94755418b8982062a0f4c29f0185027e0618a8907d20bea007c00f013d0796007829a81d3003c0744017801e005a08fc00f023d034600780d081eb003c07a4083801e020a061c00f01850776007848e83b3003c240416b801e05aa0ebc00f0571025e007809683ab003c0f24127801e049a0e9c00f03ad013e007804e83a3003c2ec41cf801e11620e6c00f07c5071e00784388387003c0e640bd801e02f20dfc00f085d01960078064837b003c0df41b7801e0fe20d4c00f104d02be00780ae804f003c01341a5801e0f0a0d0c00f0b99048e0078122833f003c1cf419b801e0dd20cbc00f06d9063e00783608313003c1af4185801e0d4a0bfc00f068505f600786b282f7003c1994179801e0bba0bac00f168d05ce0078a3882e3003c603416d801e09ba0b4c00f04c9059e00781fc82c7003c5d9415b801e2e1a0a9c00f148505260078b56825b003c0ec4129801e0742092c00f0385048600781bc8227003c59d4107801e2d52072c00f1529038e0078b3481c3003c45d40df801e22da067c00f14a1032e0078baa8193003c53e40c1801e2ed203cc00f170501c60078b5880db003c60a405b801e085c2734053801e0322026d06109da0f2493d8073012a1af43e087c90d6e1c3487183fb219a3ff40718fb0808f13e42d883bd008e01341ca90a1222a1f2c3ea875d0e1a433439483cb0712423a026c3bd09f216c4026881b0e763ac2026c047009a3b041c38eac809b13e48a987070f9e0edc2d89115222609d480d4049817621ca023c6ff092d00be1c98e75008e3f9c0098fe3070a3f4c5178fe51f7e02dc276876305ae00bc79140478bc639d41c88285008e28bc01780b7059e3c8a023c391070a3f4c7f187631f7d0086007836106a6184c1ba401b84f2049465c8287020d00560078391002a09dc02683c70782006c28182cd07160084039806b024214748d189ef031e147c48380788043085c00a401b871649ec10b8072802b0e2c00a927b0035005600a801b8722006c0654015859e008412b822d0042095c00d854f0ae20e441e383c1002a0e2c0458279086601b40834021801e)) (q (ReplayFast.packedGroup 6 0xa843918759219e42dc1f78eb8804b0174001803901f60f5c012401f87320d9c1e3847900ba000c01c801f01f60a7c012ceb700fe00ba00fc1d7003e00940c18177022e0a4a012c443042e0cbc0dd8282803f06fc13f8d8103d90076226801780320094013400784ea003c225843f00560004226843f0896003c0038017003e09dc13a801d05c20054019401f84ee09d416882cf01a603341de82fd026200cc00f8019004b014c091804f1b2e067a00fd1dd003e151c12580290522009437340338a160e6448b852700dd005e13a91dd04ee001c007844b087e1134000847907e612d401584c3002e0c1c16780d3019a124c1dc80330a160e641c189c5122d00ce0158001071600cc6f480370ac24b6440d88c4806709ec2eb840b0b221a2414681a906aa010402a81050066000a02ac0a701ce4b6438189651d3d0106088803d089203cc2f6810b006a010200bc277001e112c21f844d0002005c011801501560b8200bc277001e000400b80150772350c0268383062100ae0008013099a236a00bc2e1081e37a401b81dd020a052c1ff4007889a09d48ee802704ee020c007844b0002052c0a3800710f216c43ff4007822209dc04182bb05a20b3c00b8135069604bc2948007038e041471d8282803b003c16182bb01a6033401582b1005200740cb842d046201ca015c27704ea0b0c63a82fd028e00040cb8027003e0f14130802b005100be0008eb880332a1402a8b05005e00645838b0d024611345168b01087e17b409f8429160501861e382771715015600c8b07005e0bc4061836909262bfc1f3805506ae4b641e382771fa5015600c8b070926113451680c305e20da457f83e7005e003402a8f64805f2c34542848d1601006606182f107d207c4091889515f22c345428a790b5a1ea43d586f10fba0a74245856f003202cc01785788037064c34d83e90916006a02ac13f160101363f68d6504c1012e0008260809300dc0a387b0808b078c0f0803c8013083426192d900124102021d111015d010609f81fe807f114c1d483770212117413483d9080a101c1a78469129e322201ec03d057e069c0bd8111008200fc0a081f7032a0cd48e181b50f3e1e5c18386f70e821fc493f819f0bc6085c07582e4807b010c19a803d007e05041fa84410471010e19a8041007e05040c7819f008602f4474911104520b940dc82388087067c1238111008207dc10b82bf0a960b9201ec2bf044e069c088803f028207dc01e80611016319c0c7819f04520c1c115814b0622256a01ec1f7034e00fc0a0864f044e044402085ed0d1616d411c818f007a067a020c03f028207dc24282be807f063c15f803f048e07dc249844b034e0104633830707fe0dac31b925f097101063a387dd007e091c225822703ee0b940818334807f12a401f91ef017900fe0cf8dd703ee085c2c982e4807b0c1c518836a806b287425f401b803604e426d402f8c0217fc87e401ba2ae1eac37881f1008604f48da40198e721a9c9128651254a19ac21082eb0a8a458c2e281008017000400540178b62000c96c80548013418c7aa810d1d4d001e0418b9107ce09f2000c393072e006413b8a19072e0e4c1c68041010e0064066827700024b6401780070012005c7f183b908de23dc7e54017a5b209dc00b887b0ab609d47c7401788461054792838f1fb900261cb8393071a01040438019019a09dc00092d9005e001c03f803d00123c7490b855b04ea3c5a004c00100324b641c68041010e033413b838f00123ef4041841b05ba3f12004c019019a0104043838f00020e5c1c9838d04ee4b64017800700fe144c0048235002e0ee416e88e4802f010400c80cd010e0e3c00092d904ee0e4c16e8848800f4b645128fe91f86286462b851311061f043e38235007a1adc3ac8f2710ee0e3c7e68fdf077210547f2400187260e5c4f58001072e01dc01a83930006010400c80cd129e09dc043808d012a0e34003801b19ca0684678801702220d5422a867d0d1200fc25c808303920f7c0c78277008a0c3c0c2404580da032c0b4817502b612340ab80d90676036a01fc0e90752074483e804d20fd006e01a81a1077211e413b8259006a033405f8cf104660f8400b811105620d5422a868907b202b407484b70926020c2b2861d05c206440d785e30de61e2c04f842a8033010410b8001072e01dc00d8035008a0e4c0208095071a286400c80491f6a3ea477086bd007e1f22024ca2501261c1435c92f702a23bca00cca251f663be410a87070e42006200dc04507260f041e38041010e023404a8001071a0e5c96c804b144a019c00d871b1fd23b9c867875b007f1c9400cc01901fe04b40bd830f0549006e96c807b007e012413c80bb0ad2006c044888300fe3f0a024cf7d11423b6201fd2d90ede2154044803f00721f043e28ee321b21f3c03191131dba012476d4067872e0e4c50c804b842e0102022c39300820e341cb800300ba00e410b800325b2286405c8fd480830104022402f84ee00ba022c39300ce000c0618397008a05bc0c384471432306413b80a10782012c048811d083a0d6a033c041040a0692020c0b500e500060c6804507260e5c124824f0002000c96c8a19005e3f547bf814f0edd00061cb8393071a0104127824914320004167827500ce3ed47bd8fb305563e1a033c06700f2) (ReplayFast.packedGroup 6 0x410680050162343c3858759182e001400182d10012001401280011d0e397c006820d0162343c38487d91d5217143fd8ea50772218474f4025804a083400080050162343c385875909f21f82012c20d000a0c4c18f8321000604142d8803d02d204b4197812880431c1c3908005000208341cc800313d606ac0828792801b4b64002820d04f2098c0008003129a16c4006401f84c60032002c011001e0e440008005003e3b1c24b870b0dc6399c01d80091d16046c106825b04420c4c18f8321060e3964168815f005a37cc0f28021008d007e0028025001e00041c88e57060e252c1318df31d6e03fc00f402584221c1435c87070f9e13e402f40218222020c00d813f06e607bc01a80ce800b003c018820f0e161b8c106839106260c7c190830700120014168802101523c4481a8f73218603ec08d802d005e252c00d800710c6098c0ae803f01ad0086002802101f608341c88001060e252c131801f0b660e145274021860e037402e894b0b66098c00f4005804200941c88009041a0ed401980fb0332068c002902a806701744308efe804b008418385ab1296098c00f80fb020a01a2010c391004a008478780fb1296098c00685b110e1008616880250062083c38586db072200cc1c8868300423c4a019c2d106260c8476a810b01f6199403e4025800200942d5894b04c624ac0064025804a0b44018820f0e0e1f3c38586db00661a0c2d582d1041a0c4c18f8321008e19948768f008067043c08540258002252c975827b0062083c3838721004a24ac534402585a20c84189803305a200c410787050d720094010839104e500ce0858665093601f2017c391216d00b621292ce800b0b441c882cf0002083472385350e161b6c054831f060e0cf466a80fd036644843b28005007a027404d8045005a429c1da88d4805b1c243ec8703022a1714157805702aa02640a6813f0b9500962d480c70f2100260048019054e048c0f4821b05f605ac952873901d900260048391041a000415d826080130b0c004401d810a06a2004c2c505764b64004801702de030c00080190682009c14f8de9195a107a004c01d25b209d410684c3148a000c016820d000202c40128008805b0004740881b202500962d88302803b0aec96c802d0716000c10684c307621c2c3688001016200740128008805b0004106826103f1009615b8eef1d9e050c779401d80023a9c72687070e421c2c36d80030782453422d894d1d020094151401b831e066c0c281d3038636940cb4015815e06dc0e6817f017a365c032400d860e007a005c6b5002a10fc0058a910016005400d817516960b54246802d146e00745a1849306d22cf41f38f6500c20d5c006401d801600545a5848d0036112c00e402d889a005200dc00b002a023c35a800b027e2a4200ac01b168a002e00a800b089a063a005c00b038500560178015005a0b2a005c00b053e00bc12686b51b2e0b7a017c01b005a112c165402d853e002e03880e5005a05cc00580e3061200bc6678106805f00b40b986b51b2e00ba005c037005a05cc0398033001601dc10b911704c205241c88d97061e1ffa01bc31300e5002e00d8107005a05cc00580728067006c083802d02e60484039810500170c4c005830f005f112c0a4402d88a2005422681068037070c00a80f50036048406f80e101ca2dec0c980ff0c99006e0f980f50ca201cc01683e9053e22b44588a910036122c2d68a370f521eac19282170e721bc43ee80eb0bc6458a016c0f505aa0b7c016803d23721ad2016c53700e500560e1801505be0054126802f005a048435a85ed0b620f4a017c1e705bd005600a89bf01c900560c2848b03e200b41f480e1002a12ba016c073042e122c2a580f48057072c1e8402584f64baa00fc16702f204945908168803b1ad45a08d2908522d2200ac0e501be07d40894011859e004416c800102c60982008c01903d204dc00e8053004e0974173848905f1001e0088007000200b400a801d004a1134225801f01fe041472b802b129a49a450f82431c9100460038001005a005400e8025089a112c00f80ff020a396472b838524f6393c90b8559059a39441da8010805b009400a801d000209ec0168385042e12a413082d1005e37cc2d985b1145e4244054881a805f0fc415187250efd00b60128015003a001c000802b23ba0f74131839b079212a41e3836907da11e43bc8753042e2894099835d13d60342015c001004a0e640038cbf0cee10dc4ed4025800e00741c8838b24f62424015401f805e192200ac01d000e1134000805d003e00f404b80fb002a00941eb8357070a003410b81ea802b00040098391002a23e200fc01d000e112c2268001003e0c1c01683c1078e00cc1c5927b120e09e49268d6480670c1c017c04d0456097a016c01d003e0c1c003844b089a00041c8802d12a20f5c02d401f800e0174000827b003e0e441c2802d01f60f5c75b802f1d5613b497b87c10f9243a438684ab23323a0c1388bce805b0e141c8801d000e11340008033042e0174130802d059e293c0d185ab09da250c041811f1eb900ce1c2927b072200740038001076a085c008c27904b644241438a49045a08bc1b183650f6e0c642048010803f0074003844b087e00041e083c7003e0e2c93d89070057085c13c401f8006017413d801f004a))) (q (q (ReplayFast.packedGroup 4 0xec0d0400d9662006409181e901460e0422682e704ba07141474005800a008c0068217002d001600882d10009003e003843f007a103c0234005859a008c15d80170626006c000800703f60014433800f04ea00dc00a8002801f000412d8033000e114c13c8051005e00b4018802902ca10c423f89c10766077a002c001059a003c13c803b000a007a011c0011b86008c62280c280470b340114005800a041407f802480472cc401d80c2801b0004011400b801a002a00dc27b0035010e021800a800f001c005402b8056002a002c005179d011e0028560808b110c0054041a4d2002a01fc27b02b100f613d8196807700145174039a4f6002a01bd1dd001500d6373800a806708b40054031850e002a017c26d001500b6135800a804b001472440218456002a004c00501e20b82001c005093a000a002c011000a008406180170012083417085e300a605ac1c081c1089a0512010c005002e0c1c0108275062a0c8c0ed80c300321aa4039804f00a605ac0f491dd18ce0c3416384570e8900860028307041a09e41318019009e014c590816a801b030c00c8307000e0a7c20c4005802200141068001001203541704005a5b20014010800300260014000800d1d4e092c8008059041a130c1d34021801a00140008ea700620084107400d8022) (ReplayFast.packedGroup 2 0x6c63a8049008e010a004c2e1010a0e44226844706820e2c004803d007200840578048800f005c2238009004d000e002839700220014005854f049609440098391063e0c4c15d80030036001c0208014801701d40054005800a000488b806a800b0014006830700ea085c025400d800a003400b8217008a)) (q (ReplayFast.packedGroup 1 0x87c0ea8271003a01d401a4003800a000c042839105c2001c2a383c500120e2c007817d08a6002c015861b05e604ac01f865b0875002e170800f08a6) (ReplayFast.packedGroup 0 0x10022001400380130005001e0028085042e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27840 : (runProg 6 (evenMask 217) (s27840,get4 s27840 0) p27840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R Z7360 u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4892,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,Z5858,Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R Z6639 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4184 u78 78),Z7765,(R (R Z167 u20 20) u36 36)⟩,⟨(R u24 Z1133 24),(R (R Z5058 u20 20) u78 78),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2354,Z6063,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z6783,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4540 u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1390,(R (R (R Z5261 u20 20) u96 96) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2569 113),Z6199,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7015,Z3467,Z3467⟩⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨Z1808,Z5650,Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6460,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,Z7185,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4004 u93 93),(R Z7486 u118 118),(R u65 Z26 65)⟩,⟨Z917,(R Z4917 u78 78),Z917,Z917⟩,⟨Z2153,Z5939,Z2153,Z2153⟩,⟨Z3073,(R Z6668 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z201 1),(R Z4242 u20 20),Z7812,(R u1 Z201 1)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6098,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6841 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4640,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1435 90),(R Z5303 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2624 113),(R Z6227 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z4773 u20 20) u96 96),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1892 u38 38),(R (R Z5735 u96 96) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6542 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3742,Z7232,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u126 126),(R Z7650 u118 118),(R u65 Z62 65)⟩,⟨Z969,Z4987,Z969,Z969⟩,⟨(R u108 Z2274 108),Z5992,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),Z6708,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z249,(R Z4422 u93 93),Z7850,Z249⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5183 u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2514 49),Z6135,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6878,Z3325,Z3325⟩⟩,⟨⟨Z474,Z4676,Z474,Z474⟩,⟨(R u24 Z1624 24),(R Z5458 u96 96),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u100 Z2685 100),(R Z6266 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3596,(R Z7111 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z737 15),(R Z4827 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5821 u106 106),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2912,Z6568,Z2912,Z2912⟩,⟨Z3793,Z7262,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4120 u126 126),Z7737,(R u1 Z103 1)⟩,⟨(R Z1022 u88 88),Z5034,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2318,(R Z6024 u118 118),Z2318,Z2318⟩,⟨Z3183,(R Z6741 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4488 u93 93) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1338 90),(R Z5219 u20 20),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2535 113),(R Z6162 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z6907,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z545 79),Z4724,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1737 u38 38),(R (R Z5601 u96 96) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z6338,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7151,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z759 15),(R Z4857 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z5840 u106 106),Z2029,Z2029⟩,⟨Z2961,Z6600,Z2961,Z2961⟩,⟨Z3854,Z7282,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R Z7379 u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4896,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2128,Z5864,Z2128,Z2128⟩,⟨(R u63 Z3036 63),(R Z6644 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4194 u20 20),(R (R Z7780 u104 104) u118 118),(R u100 Z180 100)⟩,⟨Z1168,(R (R Z5069 u20 20) u78 78),Z1168,Z1168⟩,⟨Z2361,Z6068,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z6811 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z390,(R Z4548 u96 96),Z390,Z390⟩,⟨Z1400,(R (R Z5265 u20 20) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2577 113),Z6204,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,(R (R Z7020 u104 104) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4757 u78 78) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u100 Z1848 100),(R (R Z5661 u93 93) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2823 63),Z6472,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3708,Z7194,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,(R Z7605 u104 104),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4922 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2159 u44 44),Z5956,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),Z6690,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4247 u20 20),(R Z7819 u104 104),(R u1 Z212 1)⟩,⟨Z1248,(R Z5166 u78 78),Z1248,Z1248⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z6847,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4650 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R (R Z5309 u20 20) u126 126),Z1464,Z1464⟩,⟨Z2647,Z6232,Z2647,Z2647⟩,⟨Z3555,Z7052,Z3555,Z3555⟩⟩,⟨⟨Z689,(R Z4781 u20 20),Z689,Z689⟩,⟨(R u102 Z1899 102),(R Z5739 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,Z6548,Z2871,Z2871⟩,⟨Z3758,Z7248,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u20 20),(R Z7667 u104 104),(R u65 Z66 65)⟩,⟨Z1004,(R Z5000 u93 93),Z1004,Z1004⟩,⟨(R u108 Z2278 108),Z6000,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3119,Z6714,Z3119,Z3119⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4438,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1323 90),(R Z5188 u78 78),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2520 49),Z6140,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3351,(R Z6883 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z488 90),(R Z4690 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2690 100),Z6284,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3616,(R Z7116 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R Z6575 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3800,Z7266,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4142 u78 78) u93 93),Z7744,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),Z5042,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R Z3200 u30 30),Z6747,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4496 u93 93),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,(R (R Z5236 u20 20) u96 96),Z1345,Z1345⟩,⟨(R u113 Z2540 113),Z6168,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z6915 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R Z4733 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1782,(R Z5625 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6346,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,(R (R Z7156 u104 104) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z763 15),Z4878,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2050,(R (R Z5846 u106 106) u126 126),Z2050,Z2050⟩,⟨Z2971,Z6608,Z2971,Z2971⟩,⟨Z3863,(R Z7290 u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u78 78),Z7426,(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4900 u126 126),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2134 u106 106),(R Z5870 u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6651 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4209 u20 20) u96 96),(R Z7794 u118 118),(R u100 Z185 100)⟩,⟨(R Z1177 u88 88),(R (R Z5091 u78 78) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2370 u38 38),Z6079,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3261 127),Z6821,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4622 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5288 u20 20),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2596 49),Z6210,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,(R Z7034 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z618,(R Z4763 u78 78),Z618,Z618⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5725 u96 96) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2834 127),(R Z6486 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7200 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R Z7615 u104 104),(R u1 Z38 1)⟩,⟨Z951,(R Z4933 u20 20),Z951,Z951⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨(R Z3097 u44 44),(R Z6696 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4327 u96 96),(R Z7827 u104 104),(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),(R (R Z5172 u78 78) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2478,Z6112,Z2478,Z2478⟩,⟨(R u127 Z3298 127),Z6859,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4656 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),(R Z5432 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6244,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3572,Z7067,Z3572,Z3572⟩⟩,⟨⟨(R Z696 u30 30),(R Z4801 u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 Z1906 102),(R (R Z5749 u96 96) u126 126),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2875 24),Z6558,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3763,Z7253,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,Z4092,(R Z7672 u104 104),Z87⟩,⟨Z1011,(R Z5009 u96 96),Z1011,Z1011⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6008,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3128 63),Z6723,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4458,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5192 u78 78) u126 126),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2527 113),Z6146,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z6894 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z513 15),(R Z4706 u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2695,Z6292,Z2695,Z2695⟩,⟨Z3632,Z7131,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R Z4846 u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,Z5829,Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6587,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3814,(R Z7272 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4162 u78 78) u106 106),(R Z7751 u104 104),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z5048,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2343,Z6035,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z6756,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4508 u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z5243 u20 20),Z1369,Z1369⟩,⟨(R u49 Z2544 49),Z6176,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z6975 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z568,(R Z4739 u93 93),Z568,Z568⟩,⟨(R Z1787 u36 36),(R Z5635 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),Z6426,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3670,Z7169,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R Z4883 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5850 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2987 u26 26),Z6620,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3873,(R Z7325 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,Z7450,(R u65 Z22 65)⟩,⟨(R u86 Z902 86),(R Z4906 u78 78),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2143,Z5890,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R (R Z4228 u20 20) u106 106),(R (R Z7801 u104 104) u118 118),Z194⟩,⟨(R u24 Z1190 24),(R (R Z5120 u78 78) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6092,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z6826,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4630,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1428,(R (R Z5295 u20 20) u106 106),Z1428,Z1428⟩,⟨(R u49 Z2608 49),Z6220,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,Z7041,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4767 u78 78) u126 126),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5730 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7228,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,(R Z7645 u104 104),(R u1 Z42 1)⟩,⟨Z964,Z4963,Z964,Z964⟩,⟨(R u108 Z2217 108),Z5968,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),(R Z6703 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z238 65),Z4358,(R Z7831 u104 104),(R u65 Z238 65)⟩,⟨(R Z1287 u93 93),(R (R Z5176 u78 78) u106 106),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R Z2504 u104 104),Z6122,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R (R Z6867 u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z460,(R Z4662 u106 106),Z460,Z460⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5447 u93 93) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2679 100),Z6256,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3589,Z7081,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z730 15),Z4809,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1959 102),(R Z5817 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6563 u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3769,Z7257,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,Z7684,(R u1 Z91 1)⟩,⟨(R Z1018 u88 88),Z5030,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2301,Z6019,Z2301,Z2301⟩,⟨(R u127 Z3162 127),(R Z6729 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4472 u93 93) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5214 u20 20),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,Z6901,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z531 15),Z4714,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5507 u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z7139,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z753 79),(R Z4853 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2024 u104 104),Z5835,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6594 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7277 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4170 u78 78),(R Z7757 u118 118),(R Z162 u20 20)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5053 u126 126),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z6763,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z360,(R (R Z4528 u96 96) u106 106),Z360,Z360⟩,⟨Z1382,(R (R (R Z5247 u20 20) u93 93) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2548 49),Z6194,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z6998,Z3460,Z3460⟩⟩,⟨⟨(R Z588 u44 44),Z4745,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1797 100),Z5640,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6442 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,Z7176,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z793 79),(R Z4887 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,Z5854,Z2095,Z2095⟩,⟨(R u90 Z3006 90),Z6626,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3879,(R Z7355 u104 104),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7363 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4893 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R Z5859 u126 126),Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6640 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4186 u78 78) u126 126),(R Z7766 u118 118),(R u100 Z174 100)⟩,⟨(R u24 Z1136 24),(R (R Z5060 u20 20) u78 78),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2355,Z6064,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z6786 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z371,(R Z4542 u96 96),Z371,Z371⟩,⟨Z1392,(R (R Z5262 u20 20) u96 96),Z1392,Z1392⟩,⟨(R u113 Z2571 113),Z6200,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,(R Z7016 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z602,(R Z4750 u126 126),Z602,Z602⟩,⟨Z1817,(R Z5651 u126 126),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6466 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,(R Z7186 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4006 u96 96),Z7568,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z4918 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2154,Z5942,Z2154,Z2154⟩,⟨Z3075,Z6669,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z206 1),(R Z4243 u20 20),Z7814,(R u1 Z206 1)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R (R Z5144 u78 78) u96 96),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6099,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6842,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1436 90),(R Z5304 u20 20),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2633 113),(R Z6228 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨Z676,(R Z4776 u20 20),Z676,Z676⟩,⟨(R Z1893 u38 38),(R (R Z5736 u96 96) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,(R Z6543 u104 104),Z2855,Z2855⟩,⟨Z3745,Z7234,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u126 126),Z7651,(R u65 Z63 65)⟩,⟨Z998,Z4988,Z998,Z998⟩,⟨(R u108 Z2275 108),Z5994,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3114 108),(R Z6710 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4424 u93 93),(R Z7852 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5184 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2515 49),Z6136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z6879 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z481,Z4682,Z481,Z481⟩,⟨(R Z1629 u30 30),(R Z5459 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2687 100),(R Z6268 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R Z4831 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5822 u106 106) u126 126),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z6570,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R Z7263 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4124 u20 20) u78 78),(R Z7739 u118 118),(R u1 Z104 1)⟩,⟨Z1023,(R Z5038 u106 106),Z1023,Z1023⟩,⟨Z2319,Z6026,Z2319,Z2319⟩,⟨Z3188,Z6742,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z328 79),(R Z4490 u93 93),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R Z5220 u20 20),Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R Z6163 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6908,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),(R Z4726 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5604 u96 96),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2739 113),Z6340,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R Z7152 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4858 u96 96) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R (R Z5842 u106 106) u126 126),Z2038,Z2038⟩,⟨Z2965,(R Z6603 u104 104),Z2965,Z2965⟩,⟨Z3858,Z7287,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R Z7380 u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4897 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),(R Z5865 u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6646 u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z181,(R Z4195 u20 20),(R Z7781 u104 104),Z181⟩,⟨Z1171,(R (R Z5070 u20 20) u78 78),Z1171,Z1171⟩,⟨Z2364,Z6070,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z6816 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4550 u96 96) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1401,(R (R Z5266 u20 20) u96 96),Z1401,Z1401⟩,⟨(R Z2593 u118 118),(R Z6206 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3495,(R Z7021 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z608,(R Z4760 u78 78),Z608,Z608⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5683 u93 93),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2824 63),Z6480,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3710,(R Z7195 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4022 u106 106),Z7609,Z35⟩,⟨Z948,(R Z4924 u20 20),Z948,Z948⟩,⟨(R Z2162 u44 44),Z5958,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),Z6691,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4252 u20 20) u126 126),(R Z7820 u104 104),(R u1 Z213 1)⟩,⟨(R Z1256 u26 26),(R Z5168 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2468,Z6106,Z2468,Z2468⟩,⟨(R u63 Z3274 63),(R Z6849 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4652 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R Z5310 u20 20),Z1465,Z1465⟩,⟨(R Z2668 u36 36),Z6234,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3559,Z7056,Z3559,Z3559⟩⟩,⟨⟨(R Z692 u30 30),(R Z4782 u20 20),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 Z1900 102),(R Z5740 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2872 24),Z6554,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3759,Z7249,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u93 93),(R Z7669 u104 104),(R u65 Z68 65)⟩,⟨Z1005,(R Z5004 u96 96),Z1005,Z1005⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6003 u104 104),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z276 86),Z4440,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1324 90),(R (R Z5189 u78 78) u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),(R Z6142 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u90 Z499 90),(R Z4692 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5463 u96 96) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,(R Z6286 u118 118),Z2691,Z2691⟩,⟨Z3618,Z7117,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),(R Z4837 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨(R u49 Z2930 49),(R Z6576 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3810,Z7269,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4144 u78 78) u93 93),Z7747,(R u65 Z118 65)⟩,⟨(R u86 Z1052 86),Z5043,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2330,Z6031,Z2330,Z2330⟩,⟨(R Z3201 u30 30),Z6752,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4500 u93 93),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5239 u20 20),Z1364,Z1364⟩,⟨Z2541,Z6170,Z2541,Z2541⟩,⟨Z3437,(R Z6925 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z557 79),(R Z4734 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,Z5628,Z1783,Z1783⟩,⟨(R Z2750 u118 118),Z6347,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3665,(R Z7157 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z764 15),Z4880,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5847 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2976,Z6616,Z2976,Z2976⟩,⟨Z3864,Z7291,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u20 20),Z7444,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4901,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2135,(R Z5871 u126 126),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6652 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4210 u20 20) u96 96),(R Z7796 u118 118),(R u100 Z186 100)⟩,⟨(R Z1179 u88 88),(R (R Z5095 u78 78) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2376 102),Z6088,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3262 127),(R Z6822 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4624 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1422 90),(R Z5289 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2597 49),Z6211,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,Z7035,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z621 15),(R Z4764 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5726 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2837 127),(R Z6487 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,Z7201,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R (R Z7616 u104 104) u118 118),(R u1 Z39 1)⟩,⟨Z952,(R Z4934 u20 20),Z952,Z952⟩,⟨Z2209,Z5963,Z2209,Z2209⟩,⟨Z3099,Z6698,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z232 65),(R Z4328 u96 96),(R (R Z7828 u104 104) u118 118),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),(R (R Z5173 u78 78) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2479 u44 44),Z6118,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z6863 u104 104),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4657 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,(R Z5436 u106 106),Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u36 36),Z6246,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3575,Z7070,Z3575,Z3575⟩⟩,⟨⟨(R Z697 u30 30),(R Z4802 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1923,(R Z5750 u96 96),Z1923,Z1923⟩,⟨(R u24 Z2878 24),Z6559,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3764,Z7254,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,Z4098,Z7674,Z88⟩,⟨Z1012,(R Z5010 u96 96),Z1012,Z1012⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6015,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3138 63),(R Z6724 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4460,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u90 Z1328 90),(R Z5209 u20 20),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z517 15),(R Z4708 u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6298,Z2700,Z2700⟩,⟨Z3633,Z7133,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4848 u93 93) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,Z5832,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6588,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3816,(R Z7274 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4164 u78 78) u106 106),(R (R Z7752 u104 104) u118 118),(R u65 Z130 65)⟩,⟨(R u86 Z1108 86),(R Z5050 u126 126),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2344,Z6036,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z6757 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z349,(R (R Z4510 u93 93) u126 126),Z349,Z349⟩,⟨Z1371,(R Z5244 u20 20),Z1371,Z1371⟩,⟨(R u49 Z2545 49),Z6182,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z6992,Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4740 u96 96),Z573,Z573⟩,⟨(R Z1788 u36 36),(R Z5636 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u22 22),Z6436,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3680,(R Z7170 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z768 15),(R Z4884 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R (R Z5851 u106 106) u126 126),Z2083,Z2083⟩,⟨(R Z2989 u26 26),(R Z6622 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3874,Z7333,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,Z7464,(R u65 Z23 65)⟩,⟨(R u90 Z904 90),(R Z4908 u78 78),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2144,Z5891,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4236 u20 20),(R Z7802 u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1191 24),(R Z5124 u78 78),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6094 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6827 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4634,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,(R (R Z5296 u20 20) u106 106),Z1429,Z1429⟩,⟨(R u49 Z2610 49),Z6222,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7043,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z634 15),(R Z4769 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R (R Z5731 u96 96) u126 126),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3737,Z7229,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,Z7646,(R u1 Z43 1)⟩,⟨Z965,(R Z4979 u93 93),Z965,Z965⟩,⟨(R u108 Z2219 108),Z5980,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,(R Z6704 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z239 65),Z4359,(R (R Z7832 u104 104) u118 118),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5177 u78 78) u106 106) u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2509 49),Z6130,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z6868 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z463,(R Z4664 u106 106),Z463,Z463⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5451 u93 93),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2681 100),Z6260,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3591,Z7108,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z731 15),Z4810,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1968 102),(R Z5818 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6564 u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3771,(R Z7258 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R Z7685 u118 118),(R u1 Z92 1)⟩,⟨(R Z1019 u88 88),Z5031,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2302,Z6020,Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6731,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4482 u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z5215 u20 20) u106 106),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2532 113),Z6158,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z539 79),Z4716,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5587 u93 93) u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7144,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z754 79),(R Z4854 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2025 u104 104),(R Z5836 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6595 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,Z7279,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4172 u78 78),Z7758,(R Z163 u36 36)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨Z2349,Z6050,Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z6769,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4532 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1387,(R (R Z5255 u20 20) u93 93),Z1387,Z1387⟩,⟨(R u49 Z2549 49),Z6195,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7000,Z3462,Z3462⟩⟩,⟨⟨(R Z590 u44 44),Z4746,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1798 100),Z5643,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6446,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,Z7178,Z3691,Z3691⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4888 u106 106) u126 126),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2096,Z5855,Z2096,Z2096⟩,⟨(R (R Z3012 u106 106) u126 126),Z6628,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3880,Z7356,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7370 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4894,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6642 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z175,(R (R Z4188 u78 78) u126 126),(R Z7768 u118 118),Z175⟩,⟨Z1148,(R (R (R Z5062 u20 20) u78 78) u96 96),Z1148,Z1148⟩,⟨Z2358,Z6066,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6789,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4544 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1393,(R (R Z5263 u20 20) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2575 113),Z6202,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z7018 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4751 u20 20) u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5656 u93 93) u96 96) u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),(R Z6468 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,Z7190,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u96 96),(R Z7571 u104 104),(R u65 Z28 65)⟩,⟨(R Z939 u20 20),(R Z4919 u78 78),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2155,Z5943,Z2155,Z2155⟩,⟨Z3082,Z6670,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z207 1),(R Z4244 u20 20),(R Z7815 u118 118),(R u1 Z207 1)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5145 u78 78) u96 96),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6102,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z6844,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4646 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1440,(R Z5307 u20 20),Z1440,Z1440⟩,⟨(R u113 Z2635 113),Z6230,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3551,Z7050,Z3551,Z3551⟩⟩,⟨⟨Z678,(R (R Z4777 u20 20) u106 106),Z678,Z678⟩,⟨(R Z1894 u38 38),(R (R (R Z5737 u96 96) u106 106) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R Z6544 u104 104),Z2859,Z2859⟩,⟨Z3746,Z7235,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u126 126),(R Z7653 u104 104),(R u65 Z64 65)⟩,⟨Z999,Z4989,Z999,Z999⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5996,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6711 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4426 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5186 u78 78) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2517 49),Z6138,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,Z6880,Z3327,Z3327⟩⟩,⟨⟨(R Z483 u26 26),Z4684,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1659,(R Z5460 u96 96),Z1659,Z1659⟩,⟨Z2688,Z6272,Z2688,Z2688⟩,⟨Z3614,Z7114,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),Z4832,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5823,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2921 49),Z6571,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3795,Z7264,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4138 u78 78),Z7740,(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),(R Z5039 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2326,Z6027,Z2326,Z2326⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z334 79),(R Z4492 u93 93),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R (R Z5221 u20 20) u126 126),Z1343,Z1343⟩,⟨(R u113 Z2538 113),(R Z6164 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z6910 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R Z4728 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5605 u96 96),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2743 113),(R Z6342 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7154 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R Z4876 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,(R Z5843 u106 106),Z2039,Z2039⟩,⟨Z2966,(R Z6604 u104 104),Z2966,Z2966⟩,⟨Z3860,(R Z7288 u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R Z7382 u104 104),(R u1 Z9 1)⟩,⟨Z864,Z4898,Z864,Z864⟩,⟨(R Z2131 u106 106),(R Z5867 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z6647 u104 104) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4196 u20 20),Z7786,(R u100 Z183 100)⟩,⟨Z1174,(R (R Z5071 u20 20) u78 78),Z1174,Z1174⟩,⟨Z2367,Z6072,Z2367,Z2367⟩,⟨(R u127 Z3259 127),Z6819,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4552 u96 96) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1404,(R (R (R Z5267 u20 20) u96 96) u126 126),Z1404,Z1404⟩,⟨Z2594,(R Z6207 u104 104),Z2594,Z2594⟩,⟨Z3496,Z7026,Z3496,Z3496⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4761 u78 78) u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5684 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),Z6482,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,Z7198,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u106 106),(R Z7612 u104 104),(R u1 Z36 1)⟩,⟨Z949,(R (R Z4926 u20 20) u96 96),Z949,Z949⟩,⟨Z2189,Z5959,Z2189,Z2189⟩,⟨(R Z3095 u44 44),Z6692,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4325 u96 96),(R (R Z7821 u104 104) u118 118),(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),(R Z5169 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2475 u44 44),Z6108,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3295 127),Z6852,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4653 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1469 u30 30),(R (R Z5311 u20 20) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2669 u20 20),Z6236,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3560,Z7058,Z3560,Z3560⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4783 u20 20) u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1901 102),(R Z5747 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2873,Z6555,Z2873,Z2873⟩,⟨Z3760,(R Z7250 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4078 u96 96),(R Z7670 u104 104),(R u65 Z69 65)⟩,⟨Z1006,(R (R Z5005 u96 96) u106 106),Z1006,Z1006⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6004 u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3125 63),Z6721,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4442 u106 106),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5190 u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u113 Z2525 113),(R Z6143 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4698,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2692 100),(R Z6288 u118 118),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3619,Z7128,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4838 u93 93) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1983,(R Z5827 u126 126),Z1983,Z1983⟩,⟨(R u49 Z2932 49),Z6579,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3811,(R Z7270 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4148 u78 78) u96 96),(R Z7748 u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),Z5044,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨(R Z3203 u30 30),Z6754,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4502 u93 93),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R (R Z5240 u20 20) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2542 49),Z6172,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3439,(R Z6964 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z562,Z4736,Z562,Z562⟩,⟨Z1785,Z5630,Z1785,Z1785⟩,⟨Z2755,Z6410,Z2755,Z2755⟩,⟨Z3666,Z7159,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5848 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2977,Z6618,Z2977,Z2977⟩,⟨Z3866,(R Z7292 u118 118),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u20 20),Z7445,(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4902 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2141,(R Z5872 u126 126),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z6658,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4211 u20 20) u96 96),(R Z7799 u104 104),(R u100 Z187 100)⟩,⟨(R Z1180 u88 88),(R Z5099 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6090,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u127 Z3263 127),Z6823,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4626,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1423 90),(R Z5290 u20 20),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2598 49),Z6212,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z622 15),(R Z4765 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1860 100),(R Z5728 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,Z7215,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4034,(R Z7630 u118 118),(R u1 Z40 1)⟩,⟨Z960,(R Z4935 u20 20),Z960,Z960⟩,⟨(R Z2212 u44 44),Z5964,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6700,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4344 u106 106),(R Z7829 u104 104),(R u65 Z233 65)⟩,⟨(R u90 Z1271 90),(R (R Z5174 u78 78) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2492 108),Z6120,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3317,(R Z6865 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z455,(R Z4658 u106 106),Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5440,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6248,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3578,Z7072,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),(R Z4806 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1955 102),(R (R Z5751 u96 96) u126 126),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6560,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3765,(R Z7255 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R Z7676 u118 118),(R u1 Z89 1)⟩,⟨Z1016,(R (R Z5011 u96 96) u126 126),Z1016,Z1016⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R u63 Z3139 63),Z6727,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z300,(R Z4466 u126 126),Z300,Z300⟩,⟨(R u90 Z1329 90),(R (R Z5210 u20 20) u93 93),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2529 113),Z6154,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,Z6898,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z518 15),Z4710,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6302,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,(R Z7135 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),(R Z4851 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2019,Z5833,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6591,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3817,(R Z7275 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,(R Z4166 u78 78),(R Z7753 u104 104),Z139⟩,⟨(R u94 (R u86 Z1110 86) 94),Z5051,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2345,Z6038,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z6760,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z353,(R (R Z4512 u93 93) u126 126),Z353,Z353⟩,⟨Z1375,(R Z5245 u20 20),Z1375,Z1375⟩,⟨(R u49 Z2546 49),Z6184,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z6994 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z579,Z4743,Z579,Z579⟩,⟨(R Z1789 u36 36),(R (R Z5637 u106 106) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6438,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,Z7171,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z789 79),(R Z4885 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2084,(R (R Z5852 u106 106) u126 126),Z2084,Z2084⟩,⟨(R Z2990 u26 26),(R Z6623 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3875,(R Z7336 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4000,Z7467,(R u65 Z24 65)⟩,⟨(R u90 (R u86 Z907 86) 90),(R (R Z4910 u78 78) u96 96),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2145,Z5918,Z2145,Z2145⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z199 1),(R Z4240 u20 20),Z7804,(R u1 Z199 1)⟩,⟨(R u24 Z1192 24),(R Z5125 u78 78),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6095 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z6828,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4636,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1430,(R (R (R Z5297 u20 20) u106 106) u126 126),Z1430,Z1430⟩,⟨(R u113 Z2621 113),Z6224,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,Z7044,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),(R Z4771 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,(R (R Z5733 u96 96) u106 106),Z1886,Z1886⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7230,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,Z7648,(R u1 Z44 1)⟩,⟨Z966,Z4983,Z966,Z966⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z6706,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z244,Z4360,Z7839,Z244⟩,⟨(R u90 Z1317 90),(R Z5178 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,Z6870,Z3323,Z3323⟩⟩,⟨⟨Z470,(R Z4668 u106 106),Z470,Z470⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5456 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,Z6262,Z2682,Z2682⟩,⟨Z3593,Z7109,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z732 15),Z4811,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5819 u106 106),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6566,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3773,Z7259,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R Z7734 u104 104),(R u1 Z100 1)⟩,⟨Z1020,Z5032,Z1020,Z1020⟩,⟨Z2312,(R Z6022 u118 118),Z2312,Z2312⟩,⟨(R (R Z3175 u93 93) u126 126),Z6736,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4484 u93 93),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5216 u20 20),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2533 113),Z6159,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z6904,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z543 79),(R Z4718 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5596 u93 93),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),Z6326,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3642,(R Z7145 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z755 79),(R Z4855 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2027 u104 104),(R Z5838 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6596 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,Z7280,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4174 u78 78),Z7763,(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1130 24),(R Z5055 u126 126),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2351,Z6054,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6772 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z366,(R Z4536 u96 96),Z366,Z366⟩,⟨Z1388,(R (R Z5256 u20 20) u93 93),Z1388,Z1388⟩,⟨(R u49 Z2550 49),Z6196,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,(R Z7002 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z591 u44 44),Z4747,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1799 100),Z5647,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6454,Z2806,Z2806⟩,⟨Z3694,Z7179,Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4890,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R Z5856 u126 126),Z2104,Z2104⟩,⟨Z3018,(R Z6631 u104 104),Z3018,Z3018⟩,⟨Z3881,Z7358,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3946 u106 106),(R Z7377 u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4895,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,Z5863,Z2122,Z2122⟩,⟨(R u63 Z3031 63),(R Z6643 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4193 u20 20),(R Z7778 u104 104),(R u100 Z177 100)⟩,⟨Z1167,(R (R (R Z5066 u20 20) u78 78) u106 106),Z1167,Z1167⟩,⟨Z2360,Z6067,Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z6808,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z380,(R Z4546 u96 96),Z380,Z380⟩,⟨Z1394,(R (R Z5264 u20 20) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2576 113),Z6203,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,(R Z7019 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z606 108),(R Z4753 u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u100 Z1847 100),(R (R Z5660 u93 93) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2820 63),Z6470,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3704,Z7192,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4018,(R Z7590 u104 104),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4920 u78 78) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨Z3086,Z6672,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z211 1),(R Z4245 u20 20),Z7816,(R u1 Z211 1)⟩,⟨Z1235,(R (R Z5146 u78 78) u96 96),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6103,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6846 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4648 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u96 96),(R Z5308 u20 20),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2636 113),Z6231,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z7051 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z682,(R Z4780 u20 20),Z682,Z682⟩,⟨(R Z1896 u38 38),(R Z5738 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z6546,Z2860,Z2860⟩,⟨Z3756,(R Z7236 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u78 78),(R Z7660 u104 104),(R u65 Z65 65)⟩,⟨Z1000,(R (R Z4991 u93 93) u96 96),Z1000,Z1000⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5999,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3117 108),Z6713,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4428 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1322 90),(R Z5187 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2518 49),Z6139,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z6881 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z484 u26 26),Z4688,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2689 100),Z6280,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3615,Z7115,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5824,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z6572,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3799,(R Z7265 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4140 u78 78),(R Z7741 u104 104),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z5040 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2328,Z6028,Z2328,Z2328⟩,⟨Z3198,(R Z6746 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z335 79),(R Z4494 u93 93),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,(R (R Z5235 u20 20) u93 93),Z1344,Z1344⟩,⟨(R u113 Z2539 113),Z6166,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,Z6914,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),(R Z4732 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R (R Z5607 u96 96) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6343 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,(R Z7155 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),Z4877,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,(R Z5844 u106 106),Z2040,Z2040⟩,⟨Z2968,Z6607,Z2968,Z2968⟩,⟨Z3861,Z7289,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3976,Z7424,(R u1 Z12 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4899,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2133 u106 106),Z5869,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6648 u104 104) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z184,(R (R Z4208 u20 20) u93 93),Z7791,Z184⟩,⟨(R Z1176 u88 88),(R (R (R Z5072 u20 20) u78 78) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2369 u38 38),(R Z6075 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),Z6820,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4621 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1413,(R (R Z5285 u20 20) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2595 49),(R Z6208 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨Z612,(R Z4762 u78 78),Z612,Z612⟩,⟨(R u100 Z1854 100),(R (R Z5690 u93 93) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2829,Z6484,Z2829,Z2829⟩,⟨Z3718,Z7199,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R Z7614 u104 104),(R u1 Z37 1)⟩,⟨Z950,(R (R Z4930 u20 20) u106 106),Z950,Z950⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨(R Z3096 u44 44),(R Z6695 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4326 u96 96),(R Z7822 u104 104),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R (R Z5171 u78 78) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2477 u44 44),Z6110,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3296 127),(R Z6856 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4654 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),(R (R Z5312 u20 20) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6242,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3561,Z7062,Z3561,Z3561⟩⟩,⟨⟨(R Z695 u30 30),Z4800,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1905 102),(R Z5748 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2874 24),Z6556,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3762,Z7251,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u96 96),(R (R Z7671 u104 104) u118 118),(R u65 Z70 65)⟩,⟨Z1010,(R Z5008 u96 96),Z1010,Z1010⟩,⟨(R u108 Z2287 108),Z6007,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3127 63),Z6722,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4444 u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5191 u78 78) u126 126),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2526 113),(R Z6144 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z6891,Z3355,Z3355⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5493 u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2693 100),Z6290,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3620,(R Z7130 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),(R Z4845 u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,Z5828,Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z6580,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3813,Z7271,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u78 78),(R Z7750 u104 104),(R u65 Z127 65)⟩,⟨(R Z1075 u93 93),Z5047,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2342,Z6034,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6755,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4504 u93 93),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1367,(R Z5241 u20 20),Z1367,Z1367⟩,⟨(R u49 Z2543 49),Z6174,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨(R Z1786 u36 36),(R Z5634 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,Z6416,Z2764,Z2764⟩,⟨Z3668,Z7162,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z766 15),(R Z4882 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5849 u106 106) u126 126),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2982,Z6619,Z2982,Z2982⟩,⟨Z3868,Z7297,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R Z7446 u104 104),(R u65 Z21 65)⟩,⟨(R u90 (R u86 Z901 86) 90),(R Z4903 u126 126),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2142,Z5887,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z188,(R Z4224 u20 20),(R Z7800 u104 104),Z188⟩,⟨Z1181,(R (R Z5116 u78 78) u96 96),Z1181,Z1181⟩,⟨Z2401,Z6091,Z2401,Z2401⟩,⟨Z3264,Z6825,Z3264,Z3264⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨(R u90 Z1424 90),(R (R Z5294 u20 20) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2606 49),Z6218,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3506,Z7038,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z630 15),(R Z4766 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5729 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,(R Z7220 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,Z7643,(R u1 Z41 1)⟩,⟨Z961,(R Z4955 u96 96),Z961,Z961⟩,⟨(R Z2214 u44 44),Z5966,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R Z6702 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4357,(R (R Z7830 u104 104) u118 118),(R u65 Z237 65)⟩,⟨Z1277,(R (R Z5175 u78 78) u106 106),Z1277,Z1277⟩,⟨(R u108 Z2493 108),Z6121,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3318,(R Z6866 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4660 u106 106),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5443 u93 93) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6254,Z2678,Z2678⟩,⟨Z3585,(R Z7075 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z728 15),Z4807,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1957 102),(R (R Z5752 u96 96) u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6562 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3767,Z7256,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4110,Z7677,(R u1 Z90 1)⟩,⟨(R Z1017 u88 88),(R Z5029 u106 106),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6728,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4468 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1330 90),(R (R Z5211 u20 20) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),Z4712,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨(R u49 Z2705 49),Z6310,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3637,Z7136,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4852 u96 96) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2022,(R Z5834 u126 126),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6592,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3820,(R (R Z7276 u104 104) u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z141,(R Z4168 u78 78),Z7755,Z141⟩,⟨(R u94 (R u86 Z1119 86) 94),Z5052,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z6762 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4524 u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1381,(R (R Z5246 u20 20) u126 126),Z1381,Z1381⟩,⟨(R u49 Z2547 49),Z6186,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩,⟨⟨(R Z587 u44 44),(R Z4744 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u100 Z1796 100),Z5638,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6440,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,(R Z7172 u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z791 79),(R Z4886 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2086,Z5853,Z2086,Z2086⟩,⟨(R u90 Z2995 90),(R Z6624 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3878,Z7353,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u93 93),(R Z7471 u104 104),(R u65 Z25 65)⟩,⟨(R u90 (R u86 Z908 86) 90),(R Z4916 u78 78),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2146,Z5938,Z2146,Z2146⟩,⟨Z3071,(R Z6667 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z200 1),(R Z4241 u20 20),Z7807,(R u1 Z200 1)⟩,⟨(R u24 Z1202 24),(R (R Z5140 u78 78) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6096 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6840,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4638,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1434 90),(R Z5299 u20 20),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2622 113),(R Z6226 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R Z7046 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4772 u20 20) u93 93),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1891,(R (R Z5734 u96 96) u106 106),Z1891,Z1891⟩,⟨(R u127 Z2850 127),(R Z6541 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3741,(R Z7231 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4045 u126 126),Z7649,(R u1 Z45 1)⟩,⟨Z967,(R Z4984 u106 106),Z967,Z967⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5990,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3111 108),Z6707,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z247,(R Z4368 u126 126),(R Z7849 u118 118),Z247⟩,⟨(R u90 Z1318 90),(R Z5179 u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2511 49),Z6134,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6873,Z3324,Z3324⟩⟩,⟨⟨Z472,(R (R Z4672 u106 106) u126 126),Z472,Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5457 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2683 100),Z6264,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3595,Z7110,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z734 15),(R Z4812 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5820 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6567,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3774,Z7261,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,Z7735,(R u1 Z101 1)⟩,⟨(R Z1021 u88 88),Z5033,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2313,(R Z6023 u118 118),Z2313,Z2313⟩,⟨Z3182,Z6738,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4486 u93 93) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1334 90),(R Z5218 u20 20),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2534 113),Z6160,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z6905,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z544 79),(R Z4720 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1736 u36 36),(R Z5600 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6336,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z757 79),(R Z4856 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),(R Z5839 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6599,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3848,(R Z7281 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4176 u78 78),(R Z7764 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨(R u24 Z1132 24),(R Z5056 u126 126),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2352,Z6062,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4538 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1389,(R (R Z5260 u20 20) u96 96),Z1389,Z1389⟩,⟨(R u49 Z2551 49),Z6198,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7013,Z3465,Z3465⟩⟩,⟨⟨(R u108 Z595 108),Z4748,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u100 Z1800 100),Z5648,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2808 63),Z6456,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3696,(R Z7181 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4891,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2105,Z5857,Z2105,Z2105⟩,⟨(R u63 Z3019 63),(R Z6632 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3882,Z7359,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27840 ok27840)
