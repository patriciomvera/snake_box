import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s27402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134371) (lf 8117540273311982485564) (lf 57349)) (node (lf 7046766629) (lf 837755300114546716) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 891794096455729172) (lf 14698504331) (lf 14698504331)) (node (lf 138555110105316) (lf 7453331357280361742344) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1384585) (lf 878297596391964716) (lf 1384585) (lf 1384585)) (node (lf 855780147877691534) (lf 92366493712424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 1004423674323501094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672121417788) (lf 7231871355800711905300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1761431) (lf 1135014321366990912) (lf 1761431) (lf 1761431)) (node (lf 100617327796375) (lf 864791190456238134) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 891816086688284732) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 1062947375842476068) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 95665028186128) (lf 778273) (lf 778273)) (node (lf 1135011022429847708) (lf 882810539452432392) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 990889780730855474) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597579) (lf 107215269134352) (lf 8117540277710028996676) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 6420241649148895789096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1941645) (lf 1099000914557960212) (lf 1941645) (lf 1941645)) (node (lf 16577781943) (lf 765688905285795852) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652990688889487364) (lf 837765199141748782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020234769) (lf 9150404810258172526636) (lf 3020234769) (lf 3020234769)) (node (lf 16711885015) (lf 1099000916034355242) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 945837291111645204) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118757323341960) (lf 119859854573658) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120639529) (lf 864793389479493690) (lf 8120639529) (lf 8120639529)) (node (lf 7047258149) (lf 945863680263340100) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1044938474622779428) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 105558351282192) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 1098953083654496264) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 1062972122370768988) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3318163) (lf 7969939293626715226162) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 878301993364799516) (lf 9002983996548232970314) (lf 13221568645)) (node (lf 4094009387) (lf 9150368779262130241576) (lf 4094009387) (lf 4094009387)) (node (lf 120410953375891) (lf 108864469516324) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283609) (lf 7231925394598193938444) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 981879283209945132) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 1004421476105519154) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 819740897712504848) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 105560633245760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 909835989198389318) (lf 7986815079) (lf 7986815079)) (node (lf 3326257) (lf 1062968266563715108) (lf 3326257) (lf 3326257))) (node (node (lf 352291) (lf 1135043453861691408) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 882782499154460684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 8117197971152999383048) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 909834881834975288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 819747502097350696) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 864783492666884136) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852417045) (lf 127558314950692) (lf 7852417045) (lf 7852417045)) (node (lf 16980599003) (lf 8560262104693537964044) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 107214866743354) (lf 12013756563) (lf 12013756563)) (node (lf 4094107685) (lf 9297996778346138517550) (lf 4094107685) (lf 4094107685)) (node (lf 778331) (lf 122609103093816) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 972868784883023908) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 783720896249823248) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107757) (lf 1135024762163953750) (lf 8389107757) (lf 8389107757)) (node (lf 13282160193960349040680) (lf 972888576562495562) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 7231925411090868355114) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707362447522) (lf 774704903049543708) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638143173) (lf 1098983321835044876) (lf 15638143173) (lf 15638143173)) (node (lf 9224480056519836713138) (lf 747672308692598792) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539321) (lf 1098999263142838328) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 90119) (lf 92369915805712) (lf 8707854098070271393852) (lf 90119)) (node (lf 3825541129) (lf 864776897878818844) (lf 3825541129) (lf 3825541129)) (node (lf 1810635) (lf 945837291984273428) (lf 1810635) (lf 1810635)) (node (lf 8121147479) (lf 8707709954294892953608) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 878307491996762156) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1134999473396514856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 860285396771553322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 8707628896098669903892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 13087014990) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220161190) (lf 100062001217590) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 1004421476776607804) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 108856349229092) (lf 3211529) (lf 3211529))) (node (node (lf 516111) (lf 864791188308672528) (lf 516111) (lf 516111)) (node (lf 516151) (lf 1004411577682149384) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 7231970451485188653106) (lf 3227987) (lf 3227987)))) (node (node (node (lf 872488965) (lf 10939531280) (lf 8707854102468317904964) (lf 872488965)) (node (lf 102815948431499) (lf 774711500119310376) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970471896088716) (lf 122606955348004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528306077785) (lf 882782497342259212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537246859) (lf 107214061289518) (lf 10537246859) (lf 10537246859)) (node (lf 7583670289) (lf 7896071249239915102252) (lf 7583670289) (lf 7583670289)) (node (lf 67626206978123) (lf 1004406082942500914) (lf 67626206978123) (lf 67626206978123)) (node (lf 9335178535360133824700) (lf 1098959680723943444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 136350381572192) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 963872582355566650) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852564549) (lf 1004421477313478724) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 972885277557686308) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 105560632983568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 105012755988492) (lf 680003) (lf 680003)) (node (lf 15906726061) (lf 1062977070374420584) (lf 15906726061) (lf 15906726061)) (node (lf 3473761) (lf 8560280139982768406578) (lf 3473761) (lf 3473761)))) (node (node (node (lf 882786900221427845) (lf 878307490923020316) (lf 8560262143176444936274) (lf 882786900221427845)) (node (lf 24741897609229) (lf 7896026211044618059816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771729391762) (lf 111057050353700) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 972854491232010252) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1140957193) (lf 100066497658934) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376418857106) (lf 1116987273641721900) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869853) (lf 1044940128856637490) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 7969939277134040809492) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 1116978477548142608) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 1135012667536048192) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 972886377539240006) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 1098999263142838308) (lf 3424567) (lf 3424567))) (node (node (lf 3020234789) (lf 6862945485923151052828) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575395639430) (lf 909804096918732812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771)) (node (lf 3244397) (lf 1044942872669356088) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061023700435124228) (lf 878307491728326696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 864783494948585512) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852466245) (lf 134153237332004) (lf 7852466245) (lf 7852466245)) (node (lf 16846250203) (lf 9003074034455920082956) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 1135009371618508858) (lf 1220629) (lf 1220629)) (node (lf 7852204069) (lf 9150449847353957941294) (lf 7852204069) (lf 7852204069)) (node (lf 1827031) (lf 118760074313784) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 846770192460890148) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 94563234840592) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 138546787516512) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016103) (lf 1004423676739420234) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 8707709972986590625834) (lf 3342661) (lf 3342661))) (node (node (lf 1384489) (lf 9150359765465805717532) (lf 1384489) (lf 1384489)) (node (lf 1777801) (lf 122605478903828) (lf 1777801) (lf 1777801)) (node (lf 8389599349) (lf 7231925392399170682888) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 7305793462074738245692) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 95668450738192) (lf 7969885260326791331908) (lf 1204357)) (node (lf 128104447402121) (lf 8043744272225569259548) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624713357) (lf 1004421474092253204) (lf 13624713357) (lf 13624713357)) (node (lf 7986667575) (lf 8560262102494514708488) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 94568939520044) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 783720899605282860) (lf 7583686701) (lf 7583686701)) (node (lf 1777753) (lf 882798991828877354) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 7748434233061047418900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14563860617) (lf 981902379597906006) (lf 14563860617) (lf 14563860617)) (node (lf 4362543159) (lf 9298140897932261146678) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 1044957721713770556) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 127550328602660) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 1116992771199516688) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 1004421473286946824) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 1062968266563772504) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 9002857882564526833714) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 136352529055760) (lf 9003074065242245660740) (lf 1409392645)) (node (lf 129204361715851) (lf 774711502401011752) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 14965735460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 113643749955258445950943320) (lf 1044912086343516172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11610988677) (lf 95668451278894) (lf 11610988677) (lf 11610988677)) (node (lf 7583834129) (lf 9150449846254446313516) (lf 7583834129) (lf 7583834129)) (node (lf 121510733439179) (lf 891817741525762098) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 7969840197942238478356) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 136350381572208) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 1135009369001164858) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1098986069003108388) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 117655261069328) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 860280996711710732) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 1099008064269221996) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162467) (lf 882808885621522488) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4765048839) (lf 89620667564060) (lf 9003056058540317540434) (lf 4765048839)) (node (lf 3020201997) (lf 9297978760649094119464) (lf 3020201997) (lf 3020201997)) (node (lf 5973368901) (lf 118760074313764) (lf 5973368901) (lf 5973368901)) (node (lf 2056315) (lf 7305757406889440149516) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1116999922186387510) (lf 5570207763) (lf 5570207763)) (node (lf 3825623061) (lf 9298276000423524368428) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057693) (lf 1099000916571226162) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 819747494782369808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 119853210615886) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 1044943972181205062) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 846767993437749286) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 756690505747988508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777863) (lf 1004421473555382284) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 801715503818375176) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 972888576092618808) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188972292932182022) (lf 981891932425502760) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1062952877763674252) (lf 8043744278822639026216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241689621) (lf 1004400584578973734) (lf 6241689621) (lf 6241689621)) (node (lf 68727732084845) (lf 846758097832935444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312389) (lf 981891934036115520) (lf 10537312389) (lf 10537312389)) (node (lf 7852236821) (lf 9298140893534214635566) (lf 7852236821) (lf 7852236821)) (node (lf 12987084341976450695200) (lf 122610311200824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 1062942977795899428) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 94565516541968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 666607518017028104) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899561) (lf 1062960569982378058) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260743) (lf 9002983978956046925866) (lf 3260743) (lf 3260743))) (node (node (lf 57727112241189) (lf 783712103512260636) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 1024117) (lf 909801896486043656) (lf 1024117) (lf 1024117)) (node (lf 3539325) (lf 8560172059089269456956) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 107214866432016) (lf 8117513256112264724548) (lf 1204359)) (node (lf 127554691580040) (lf 1116978477548699676) (lf 127554691580040) (lf 127554691580040)) (node (lf 1941701) (lf 1044957719029415956) (lf 1941701) (lf 1941701)) (node (lf 16712130743) (lf 7231790286609372577804) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 1116987276527599660) (lf 13624500363) (lf 13624500363)) (node (lf 4362461201) (lf 7084369473998944649260) (lf 4362461201) (lf 4362461201)) (node (lf 8120967257) (lf 990896932791222314) (lf 8120967257) (lf 8120967257)) (node (lf 139104664527069) (lf 9002812830075578630164) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14563942537) (lf 1117010368419266646) (lf 14563942537) (lf 14563942537)) (node (lf 66524816023607) (lf 1116992771199991862) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 891816085010481188) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 102261024309264) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1062954524547579912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930605) (lf 1044956066809110620) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277145) (lf 8707746006181656166450) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 878294296783290396) (lf 9003074066341757288518) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 7084333443002902364200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7718264915) (lf 122608163455012) (lf 7718264915) (lf 7718264915)) (node (lf 113643749955257345633878072) (lf 6936741460621285212172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3154255887) (lf 1135002774548742190) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 8043744281021662281772) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 945860937054306354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007679) (lf 9002857866071852417044) (lf 1007679) (lf 1007679))) (node (node (lf 14698111123) (lf 1135043458626453624) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 963875880890449984) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547845) (lf 1062972120760156228) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 990907372917112868) (lf 3326247) (lf 3326247))) (node (node (lf 12953329821) (lf 136347495694352) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 105012756152332) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 630578717038575624) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 1044938474622779448) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 9003074076237361938520) (lf 13355786375)) (node (lf 7315234829) (lf 837761896110571560) (lf 7315234829) (lf 7315234829)) (node (lf 7852499027) (lf 120952655151140) (lf 7852499027) (lf 7852499027)) (node (lf 8255332443) (lf 8707709956493916209164) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 107214866595898) (lf 12013707411) (lf 12013707411)) (node (lf 7852236851) (lf 7084387489496965791790) (lf 7852236851) (lf 7852236851)) (node (lf 139103053766813) (lf 107758515421240) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 9003056024455457079316) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186389) (lf 92365419511824) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575901) (lf 9150566962934502342742) (lf 4362575901) (lf 4362575901)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9002893904764476096550) (lf 3440961) (lf 3440961))) (node (node (lf 100616656707719) (lf 6420241642551826022428) (lf 100616656707719) (lf 100616656707719)) (node (lf 15637995657) (lf 1044957718492545036) (lf 15637995657) (lf 15637995657)) (node (lf 16577880243) (lf 972852292208590856) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 990910671452045368) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11342520455) (lf 107213658914856) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 9298122875837170237480) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711205908) (lf 1004411579695415334) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 68727329366109) (lf 990873288056274964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 107215269527616) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 1116988373153480750) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 134153237332024) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 882803388063301668) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 837765192095219728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905906333) (lf 860280996443275272) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925227) (lf 1004421478253002834) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 882803388063350834) (lf 3195211) (lf 3195211))) (node (node (lf 57728185999399) (lf 7084369465202851627036) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 1004406080929234964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135043461982863588) (lf 1044909887320424456) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3473791) (lf 8560199080687033729084) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90117) (lf 13087014947) (lf 8560262131081817030716) (lf 90117)) (node (lf 31338833158153) (lf 9297996768450533867548) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 909808494965243924) (lf 15772246155) (lf 15772246155)) (node (lf 2023543) (lf 7748479262460251439112) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 878301994438541356) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1116985074618466344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1044926379995160614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852565098911132447113276) (lf 7748380189865518874644) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159251) (lf 117660831105102) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 864791191529979958) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 1004411581171810364) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 1116988373152940048) (lf 221207) (lf 221207)) (node (lf 1135012671898615964) (lf 882780300131205128) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 1044932977064607794) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 13086867472) (lf 8707836088069808390212) (lf 1335443)) (node (lf 102816082665643) (lf 6715389554328785485864) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611397) (lf 105014500835364) (lf 15906611397) (lf 15906611397)) (node (lf 16577650871) (lf 801717702841630732) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652997285959254020) (lf 878304193596047406) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583670313) (lf 7084387488397454164012) (lf 7583670313) (lf 7583670313)) (node (lf 2040025) (lf 105015306289202) (lf 2040025) (lf 2040025)) (node (lf 9445872513900345131196) (lf 972858889278521364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118757994446984) (lf 1135026965952036954) (lf 118757994446984) (lf 118757994446984)) (node (lf 66524816023593) (lf 864793390553235514) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 1062952873400696868) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 963875879145439248) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 1098999268176199772) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375457) (lf 9002956961756329164850) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 837759151358033948) (lf 9003002010946742485066) (lf 10000375941)) (node (lf 3020251149) (lf 9297942731852075089960) (lf 3020251149) (lf 3020251149)) (node (lf 133605361344659) (lf 108858027065380) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641238745) (lf 9002812825677532119052) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745222791) (lf 107214598160438) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 981879284283686956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057755) (lf 990896933328093234) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 8707745989688981749780) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 837755296490422288) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1116998268757999680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 909835982755938374) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 1098997064119549988) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 6346436651858344083484) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 1004410478438940684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211053) (lf 666607514057605128) (lf 7584211053) (lf 7584211053)) (node (lf 3342697) (lf 945863679390810168) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13356032135) (lf 837761900606865448) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 7896071247040891846696) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241853509) (lf 129755190755364) (lf 6241853509) (lf 6241853509)) (node (lf 16980598971) (lf 8707836057283482812428) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 102265521045562) (lf 14161240211) (lf 14161240211)) (node (lf 4094107669) (lf 7896071250339426730030) (lf 4094107669) (lf 4094107669)) (node (lf 778327) (lf 115461539381304) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 1044926379994693668) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 819749693805658128) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107741) (lf 1117012562409160794) (lf 8389107741) (lf 8389107741)) (node (lf 13282196222757368004648) (lf 1004421477716131914) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 882798990016839722) (lf 3195205) (lf 3195205))) (node (node (lf 8486285992611741450374) (lf 7895981168451274506268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237449) (lf 1098955282677751820) (lf 14564237449) (lf 14564237449)) (node (lf 2007157) (lf 7969741112153366380552) (lf 2007157) (lf 2007157)) (node (lf 3187075) (lf 1062977062656868408) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213658325008) (lf 9003002003250161090620) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 9150449837458353291292) (lf 7046897705) (lf 7046897705)) (node (lf 1941707) (lf 1004418175557320724) (lf 1941707) (lf 1941707)) (node (lf 8121147447) (lf 7748515291257270468616) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 107213927071788) (lf 10403029131) (lf 10403029131)) (node (lf 3154485289) (lf 9298275998224501112872) (lf 3154485289) (lf 3154485289)) (node (lf 9076798002144061571222) (lf 105014769418282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 9002776801278559600660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 13087146062) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 963870383332311094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 990895278490615868) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 115454224302116) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614215221262) (lf 963870381587218448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 909801897895477256) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 990910671653404760) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 7748479285549995622450) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 13087014928) (lf 9003002007648207601732) (lf 1409359877)) (node (lf 129205167038635) (lf 7895981175048344272936) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 105015306240036) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077753) (lf 891789696731217932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11610988683) (lf 963877534318641198) (lf 11610988683) (lf 11610988683)) (node (lf 4362412049) (lf 8043645201829859950636) (lf 4362412049) (lf 4362412049)) (node (lf 67626072629275) (lf 882810542271004722) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872510601273245884) (lf 7231970434992514236436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 136352529055840) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 102262098362426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564517) (lf 990899676537126980) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 990899676335603748) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1116998268757737488) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 76972189581324) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 1099005865245966440) (lf 16980484325) (lf 16980484325)) (node (lf 3490145) (lf 9003001997752602951730) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 9002984000946279481426) (lf 1105927)) (node (lf 59926403964965) (lf 819747497601056808) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 122609103093796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1121531563521933528) (lf 1062926485121597452) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731785) (lf 107214598307894) (lf 2214731785) (lf 2214731785)) (node (lf 8929061901273685835922) (lf 1135001672419639340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1044957721042681906) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 1134992876326060048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 1004421477447696454) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 1062977062656868388) (lf 3506487) (lf 3506487))) (node (node (lf 88255274378863047984037892) (lf 7084306414808068325404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630405) (lf 945832893937762316) (lf 1630405) (lf 1630405)) (node (lf 7852679251) (lf 8117233999950018412552) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 1062957271447273528) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188959098322862084) (lf 963862690173468712) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103365704237196) (lf 9150449844055423057960) (lf 103365704237196) (lf 103365704237196)) (node (lf 5973254165) (lf 134148203995172) (lf 5973254165) (lf 5973254165)) (node (lf 16846250171) (lf 765693303332306964) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 1135014320964337722) (lf 1946329107) (lf 1946329107)) (node (lf 7852204053) (lf 9298023799943902789678) (lf 7852204053) (lf 7852204053)) (node (lf 12987084341976450695256) (lf 118753631862840) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034753) (lf 909820588183601188) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 963864884028997648) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 1135043453861691504) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835915945) (lf 1044946171204460618) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 8117513241818613563434) (lf 3162439) (lf 3162439))) (node (node (lf 2751782949) (lf 9297933718055750565916) (lf 2751782949) (lf 2751782949)) (node (lf 1908873) (lf 860278798225293332) (lf 1908873) (lf 1908873)) (node (lf 8121131109) (lf 9002812823478508863496) (lf 8121131109) (lf 8121131109)) (node (lf 3416479) (lf 7748515319844572790844) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 107214061027344) (lf 8117459212916736180292) (lf 1335429)) (node (lf 11342758024) (lf 981870487116922908) (lf 11342758024) (lf 11342758024)) (node (lf 15906611403) (lf 990873288258060308) (lf 15906611403) (lf 15906611403)) (node (lf 16712130803) (lf 9003001974662858768392) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 107213927219244) (lf 13624270987) (lf 13624270987)) (node (lf 4362461225) (lf 783720900679024684) (lf 4362461225) (lf 4362461225)) (node (lf 6510288983) (lf 1004410480452206634) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719037) (lf 7969795161945964691476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805747849) (lf 117660831187030) (lf 10805747849) (lf 10805747849)) (node (lf 3825655849) (lf 100063075106870) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 1099000917242314812) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 129749620293668) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 1135007169977434128) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 990866691188293640) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 1062972122102333528) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 7305793456577180106802) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 138549404860432) (lf 8117513257211776352326) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 9150359772062875484200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 103358321360932) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 1062926485121433612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11611119757) (lf 107214061568046) (lf 11611119757) (lf 11611119757)) (node (lf 11215908652483279650832) (lf 9298023798844391161900) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 120410684874907) (lf 891810589130145842) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 8117414150532183326740) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 136352529055856) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 105559559356480) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 1044957722250641476) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 972886377069330468) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 119853210615824) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 1004396184787566604) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1099008059235991647) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 945859281344233528) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 107212853608476) (lf 8707854113463434182744) (lf 9597689991)) (node (lf 7315234853) (lf 7084387486198430908456) (lf 7315234853) (lf 7315234853)) (node (lf 7852466259) (lf 118753631862820) (lf 7852466259) (lf 7852466259)) (node (lf 8389615723) (lf 7969840193544191967244) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 1135014320695902262) (lf 5570453523) (lf 5570453523)) (node (lf 7852204083) (lf 7084369475098456277038) (lf 7852204083) (lf 7852204083)) (node (lf 8389369885) (lf 105015977410616) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 8117540251321749930004) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 837761893560287248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 7516979278) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 1044957722384859206) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 1044926379994841126) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 756690506821730332) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908935) (lf 990868890211549196) (lf 1908935) (lf 1908935)) (node (lf 16443662547) (lf 74770549080072) (lf 16443662547) (lf 16443662547)) (node (lf 3457393) (lf 972892974139195448) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188972292932182020) (lf 92369916264488) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 129754989961356) (lf 963862685677174824) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852498965) (lf 105014500982822) (lf 7852498965) (lf 7852498965)) (node (lf 68727732019293) (lf 882786895388770324) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85771907383428) (lf 105564055797824) (lf 85771907383428) (lf 85771907383428)) (node (lf 7852040213) (lf 95665028595758) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450662432) (lf 127556167467064) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050817) (lf 1098971775351734308) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939732) (lf 1116987273641295888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557073053) (lf 105012487553032) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241449) (lf 1062972121162809418) (lf 15638241449) (lf 15638241449)) (node (lf 3293511) (lf 9003001993354556440618) (lf 3293511) (lf 3293511))) (node (node (lf 3825541159) (lf 783712104586002460) (lf 3825541159) (lf 3825541159)) (node (lf 50033081278475) (lf 105013293023252) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104933028083) (lf 945830694041878536) (lf 139104933028083) (lf 139104933028083)) (node (lf 3359103) (lf 8707746011679214305340) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 105557411520528) (lf 8560235113882099269700) (lf 1597575)) (node (lf 15570641032) (lf 1134992876326617116) (lf 15570641032) (lf 15570641032)) (node (lf 1613965) (lf 1062930883168428052) (lf 1613965) (lf 1613965)) (node (lf 16577880279) (lf 7748299120674179547148) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 1116999921515298860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834159) (lf 8043600165833586163756) (lf 7583834159) (lf 7583834159)) (node (lf 1549304248956297302) (lf 1004423674591936554) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139104664527037) (lf 846758097833099284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87970997764232) (lf 1135024766928781398) (lf 87970997764232) (lf 87970997764232)) (node (lf 66524279136297) (lf 1135007169977909302) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 909834889686761540) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 909830483788398628) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 102262098051088) (lf 1564827) (lf 1564827)) (node (lf 106115624304800) (lf 1062924286098661384) (lf 106115624304800) (lf 106115624304800)) (node (lf 13429788193594314408036) (lf 1044957723861254236) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 9002893911361545863218) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 774708756574732316) (lf 8117513259410799607882) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 7895990182247599030312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107586579) (lf 107764957872164) (lf 6107586579) (lf 6107586579)) (node (lf 136905775554793) (lf 8707628891700623392780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301739535) (lf 1135014320159031342) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 963864884700430380) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 756690501989793808) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 9150548936441364922432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1099008067021611204) (lf 1098986074036666436) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162411) (lf 1098993765584617508) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 138546787385360) (lf 1581217) (lf 1581217)) (node (lf 12027736550504854511682) (lf 76972189745164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 630578718380752904) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 1062952873400696888) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 9003056064037875679324) (lf 11208351879)) (node (lf 33538124849165) (lf 837761897184313384) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241804309) (lf 122610311200804) (lf 6241804309) (lf 6241804309)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 963877535123947578) (lf 14161191059) (lf 14161191059)) (node (lf 3422855189) (lf 837765194645454894) (lf 3422855189) (lf 3422855189)) (node (lf 16980353181) (lf 122608700391480) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 9003074038853966594068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 92366493253648) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389140541) (lf 9298140915524447191126) (lf 8389140541) (lf 8389140541)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 9002956955159259398182) (lf 3506497) (lf 3506497))) (node (node (lf 127005875314855) (lf 6715389547731715719196) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777861) (lf 1062954524816015372) (lf 1777861) (lf 1777861)) (node (lf 16846315731) (lf 1044909887320260616) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 1044953867785797688) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11342520453) (lf 1134999476013858856) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 981877084186689576) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 1044916484390027284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237139) (lf 1116998271643877440) (lf 1237139) (lf 1237139)) (node (lf 65424633258007) (lf 1135002771931398190) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 134155384815672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 972875381952888868) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 864786790262095888) (lf 270363) (lf 270363)) (node (lf 864795044787617948) (lf 860285394489851912) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315742795) (lf 990907373118521426) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 891810587452309554) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241161) (lf 819740901605031964) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 882810540257738772) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138555110105330) (lf 1062924286098341896) (lf 138555110105330) (lf 138555110105330)) (node (lf 3506559) (lf 7969939299124273365052) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 89620666875920) (lf 8707836083671761879100) (lf 286725)) (node (lf 57728185999397) (lf 8043645193033766928412) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 1004413777510744084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147507) (lf 8117414143935113560072) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033271307) (lf 878304193461829676) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1134999473396383784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 1098983323579875366) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 7969741118750436147220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 119859854393422) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418967) (lf 9150449851752004452406) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 1004418178241675324) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 103358120001572) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 1135002771930857488) (lf 221199) (lf 221199)) (node (lf 532543) (lf 1004410478170505224) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 1062947375842525234) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597587) (lf 117660831105040) (lf 9002983993249698086980) (lf 1597587)) (node (lf 96218878664843) (lf 6862963506918730334248) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832672909) (lf 122606686879780) (lf 14832672909) (lf 14832672909)) (node (lf 9150697582724241866934) (lf 76969572335628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887652997286160605188) (lf 864786796906020910) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362444817) (lf 837764096207568940) (lf 4362444817) (lf 4362444817)) (node (lf 1794139) (lf 122607492333618) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1044916484390191124) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118757994430600) (lf 10939662432) (lf 118757994430600) (lf 118757994430600)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 972885284470063172) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1098981670956531748) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 981890277923356688) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 666609717040283660) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 1099000919389798492) (lf 16980484331) (lf 16980484331)) (node (lf 3408225) (lf 8117540267814424346674) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 878304192388087836) (lf 9003074068540780544074) (lf 13221601413)) (node (lf 7315234859) (lf 6863008542915004121128) (lf 7315234859) (lf 7315234859)) (node (lf 1089990970954113218) (lf 122608834625572) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360920) (lf 846753699786588172) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95667109314694) (lf 963877534855512118) (lf 95667109314694) (lf 95667109314694)) (node (lf 1089973376620322978) (lf 9298140892434703007788) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555816989) (lf 990889780932476978) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 864776894657298448) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 1135012667535917120) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 1044956066809085988) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 6420223628153316507676) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 891789698409218060) (lf 15503909063) (lf 15503909063)) (node (lf 7584194665) (lf 666607515399782408) (lf 7584194665) (lf 7584194665)) (node (lf 3178861) (lf 972885277557686328) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7305658333200028598407) (lf 878304193193394216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 8043645199630836695080) (lf 130304812884139) (lf 130304812884139)) (node (lf 7852499033) (lf 129749620613156) (lf 7852499033) (lf 7852499033)) (node (lf 16846315739) (lf 9002983962463372509196) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 107214866874426) (lf 14161436819) (lf 14161436819)) (node (lf 7852236857) (lf 864786792409727022) (lf 7852236857) (lf 7852236857)) (node (lf 778319) (lf 115455096930360) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 1062940778772611108) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 837764092583575568) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 1135026961187078234) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044840) (lf 990902981514461258) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227973) (lf 972870983906426922) (lf 3227973) (lf 3227973))) (node (node (lf 8486322021408760414342) (lf 774704904257503260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15637979273) (lf 1099000914021089292) (lf 15637979273) (lf 15637979273)) (node (lf 8121131123) (lf 8560036922513145774088) (lf 8121131123) (lf 8121131123)) (node (lf 3219847) (lf 1099005860212703288) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 94568939094032) (lf 8707908141265799938108) (lf 1106053)) (node (lf 7046766601) (lf 9298023790048298139676) (lf 7046766601) (lf 7046766601)) (node (lf 1663117) (lf 972882532805312532) (lf 1663117) (lf 1663117)) (node (lf 7986896951) (lf 7969876220142187741192) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476770955) (lf 963877534184423468) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 7084333445201925619756) (lf 4362461229) (lf 4362461229)) (node (lf 9076798002144061472918) (lf 122606955462698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067180221) (lf 801722101290909716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659209) (lf 136352529055822) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220062870) (lf 9150548930943806783542) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892515) (lf 1004423675799896124) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 118753161838628) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 100062001020944) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 1004418174752014344) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 1004423677678944344) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 7969840214434912895026) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 10939662352) (lf 8707908145663846449220) (lf 2483101701)) (node (lf 102816082649227) (lf 8043555127638289121320) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339946054) (lf 122607492284452) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528305946681) (lf 972854491231846412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 95118293049477) (lf 981891932828155950) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834153) (lf 864785692898099244) (lf 7583834153) (lf 7583834153)) (node (lf 104575551798932480008470554) (lf 882803389875388466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056891) (lf 7453331363877431509012) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 138549404860512) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1135009369001033786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 1004423676336767044) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 1044942872669356068) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 1135012667535654928) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 122604942032908) (lf 1630403) (lf 1630403)) (node (lf 15906676909) (lf 1099005860212703327) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 9003056040948131495986) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 981891931620196380) (lf 8560280157574954451026) (lf 2617319431)) (node (lf 59926403964941) (lf 819747498674798632) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 115461539381284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186392) (lf 1098955282677432332) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10035172900632860393480) (lf 100066497790006) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094107699) (lf 1116987273641852972) (lf 4094107699) (lf 4094107699)) (node (lf 8389402717) (lf 1062954527366152242) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 8560235087493820203028) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 774711497837576208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124077) (lf 981902372551442510) (lf 4094124077) (lf 4094124077)) (node (lf 15638257831) (lf 990900776048754758) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1099005860212703268) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 7895963154052764991516) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 1004418175020449804) (lf 14564253893) (lf 14564253893)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 1098986069003108408) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740061023700435124228) (lf 963877533915988008) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 9298023796645367906344) (lf 129754989961386) (lf 129754989961386)) (node (lf 7852466197) (lf 134155384815652) (lf 7852466197) (lf 7852466197)) (node (lf 16846119099) (lf 801722100888141844) (lf 16846119099) (lf 16846119099))) (node (node (lf 237589) (lf 107215269249088) (lf 237589) (lf 237589)) (node (lf 4093943829) (lf 963865985285799982) (lf 4093943829) (lf 4093943829)) (node (lf 12986944728738600517664) (lf 122610042732600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657969249) (lf 972870983906312228) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730829) (lf 981879282806915088) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 630578720997998600) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257833) (lf 1044957722653294666) (lf 15638257833) (lf 15638257833)) (node (lf 3211591) (lf 8117540263416377835562) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174565) (lf 7084333436405832597532) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143113) (lf 860285395295158292) (lf 15638143113) (lf 15638143113)) (node (lf 8121131109) (lf 846751500763332616) (lf 8121131109) (lf 8121131109)) (node (lf 3441021) (lf 7969876248729490063420) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 107214597963792) (lf 8117477227315245695044) (lf 1597573)) (node (lf 15570641062) (lf 9150566931048665137180) (lf 15570641062) (lf 15570641062)) (node (lf 14832722061) (lf 1004423673115541524) (lf 14832722061) (lf 14832722061)) (node (lf 16712130791) (lf 666609714423037964) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 94568939651116) (lf 11476885643) (lf 11476885643)) (node (lf 3154452497) (lf 9150368781461153497132) (lf 3154452497) (lf 3154452497)) (node (lf 8120901719) (lf 891817740988891178) (lf 8120901719) (lf 8120901719)) (node (lf 141304224653501) (lf 8560090972305744085012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563942549) (lf 117655261069347) (lf 14563942549) (lf 14563942549)) (node (lf 8120639543) (lf 1116992771199860790) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 134148203675684) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 864793387331960848) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 1004423672310235144) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 1098997069152944216) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 7969876243231931924530) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 138551552344080) (lf 9002956972751445442630) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 9297933724652820332584) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6107619411) (lf 105015977410596) (lf 6107619411) (lf 6107619411)) (node (lf 113643491687329514818043960) (lf 1098955282677268492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 774704907278172292) (lf 1116988376039227438) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124835161132302352) (lf 94564443078700) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9224371956933029675210) (lf 1004411580500721714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 138549404860528) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 8043744292016778559552) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 1062957277017636932) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 990900775847247908) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 1135026961187029008) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 860285394758287372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 1099008066416705644) (lf 7584211023) (lf 7584211023)) (node (lf 3228003) (lf 972880879511109688) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 9003002018643323879512) (lf 10134560903)) (node (lf 4094009357) (lf 7896044225443127574568) (lf 4094009357) (lf 4094009357)) (node (lf 5973368853) (lf 122610042732580) (lf 5973368853) (lf 5973368853)) (node (lf 8389615707) (lf 8117414146134136815628) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 864793393975787578) (lf 10134659219) (lf 10134659219)) (node (lf 4094058533) (lf 819750796135940142) (lf 4094058533) (lf 4094058533)) (node (lf 16980353243) (lf 122608163455032) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 9002983966861419020308) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 864783491727163408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 138546787385422) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 1062958370959122502) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 9150341751067296202780) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630345) (lf 1004423672578670604) (lf 1630345) (lf 1630345)) (node (lf 16443662515) (lf 846751500763168776) (lf 16443662515) (lf 16443662515)) (node (lf 3482023) (lf 990907372917112888) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520455) (lf 107213658783784) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 963862686750916648) (lf 1433647) (lf 1433647)) (node (lf 7852302357) (lf 122606687027238) (lf 7852302357) (lf 7852302357)) (node (lf 68727732019261) (lf 945837291111481364) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237015) (lf 107215269396544) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966112276) (lf 1116988373153349678) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 843877) (lf 127558314950712) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 97860293378084) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939724) (lf 1135001672419213328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 122604673597448) (lf 139101174472877) (lf 139101174472877)) (node (lf 16712016041) (lf 1098989372571549770) (lf 16712016041) (lf 16712016041)) (node (lf 3342663) (lf 9003074050948594499626) (lf 3342663) (lf 3342663))) (node (node (lf 2751782921) (lf 9150368772665060474908) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063694914) (lf 122605479067668) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104933028069) (lf 972852292208754696) (lf 139104933028069) (lf 139104933028069)) (node (lf 3383707) (lf 9002893916859104002108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 105564055535632) (lf 8707809066472044118084) (lf 1204363)) (node (lf 1400875) (lf 1116978477548830748) (lf 1400875) (lf 1400875)) (node (lf 1941725) (lf 1062972117538930708) (lf 1941725) (lf 1941725)) (node (lf 16577880247) (lf 9002677717688710758412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 7583686673) (lf 819749696624312364) (lf 7583686673) (lf 7583686673)) (node (lf 16711885015) (lf 1062954526829281322) (lf 16711885015) (lf 16711885015)) (node (lf 139104664395965) (lf 882786895388934164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972865490509791368) (lf 119857706958938) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362543145) (lf 9298276005921082507318) (lf 4362543145) (lf 4362543145)) (node (lf 7852597349) (lf 909834883244310596) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 972880879511109668) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 1116994970222805008) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 1062972116733624328) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429734148749317144620) (lf 1062970471157170268) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391835) (lf 7969903264829696196658) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 878296495806578716) (lf 9002956974950468698186) (lf 9463472261)) (node (lf 1417261) (lf 783718700582027304) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 107758515421220) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554777) (lf 9002776796880513089548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301723147) (lf 878304194132918326) (lf 5301723147) (lf 5301723147)) (node (lf 133603213631667) (lf 963864885774172204) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 972882534818578482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 7969876226739257507860) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 774704900767711248) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 981890278326222912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 1098986069003329604) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 990910671452045348) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 136347495825424) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 122604942196748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 6936606350433440595976) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 1098981670956531768) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 878296496611885096) (lf 9003074078436385194076) (lf 13355835527)) (node (lf 59927477723173) (lf 9150422822457658785832) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852417093) (lf 127556167467044) (lf 7852417093) (lf 7852417093)) (node (lf 16980599027) (lf 7969876222341210996748) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 981891933633462330) (lf 12013723795) (lf 12013723795)) (node (lf 7852154917) (lf 837765195719196718) (lf 7852154917) (lf 7852154917)) (node (lf 138553297944732) (lf 108858027065400) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 91263223513124) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 1116985074618007568) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 1135024762163822678) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 945866978798223434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 8560262118987189125158) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 6862963500321660567580) (lf 100617059360903) (lf 100617059360903)) (node (lf 1908933) (lf 1062926485121916940) (lf 1908933) (lf 1908933)) (node (lf 16846315699) (lf 1062924286098178056) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 1062968266563715128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 1135014319756378152) (lf 1122437) (lf 1122437)) (node (lf 131403384971407) (lf 981877085260431400) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 1004418176765280294) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 1062930883167944724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237127) (lf 1116999922857476160) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 9298276001523035996206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 882808887433527356) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 990889780730806308) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 963865983540641808) (lf 270359) (lf 270359)) (node (lf 1135012671898730668) (lf 105012487716872) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315742763) (lf 1004423677276291154) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 945853783786061874) (lf 3260747) (lf 3260747))) (node (node (lf 3825541157) (lf 7084387479601361141788) (lf 3825541157) (lf 3825541157)) (node (lf 99740291233317385788735498) (lf 882786897200971796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355885498596) (lf 1098953083654176776) (lf 136355885498596) (lf 136355885498596)) (node (lf 107212852977692) (lf 8117513251714218213436) (lf 107212852977692) (lf 107212852977692)))))) (node (node (node (node (node (lf 548869) (lf 107212852920336) (lf 9002983988851651575868) (lf 548869)) (node (lf 57727112224777) (lf 864776896805077020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663173) (lf 945860935041040404) (lf 1663173) (lf 1663173)) (node (lf 8121147495) (lf 8560136001704948105224) (lf 8121147495) (lf 8121147495))) (node (node (lf 5033517067) (lf 864785697394393132) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1116985074618597416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1099000915765919782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 10939531342) (lf 12282159239) (lf 12282159239)) (node (lf 855784546461073558) (lf 9298023804341949300790) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925351) (lf 972880879981101116) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 107756703383588) (lf 3178761) (lf 3178761))) (node (node (lf 778267) (lf 837769590141796368) (lf 778267) (lf 778267)) (node (lf 516155) (lf 891817738707189768) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 1098993770618060882) (lf 15906726059) (lf 15906726059)) (node (lf 3195219) (lf 1098976173398360114) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7158066364012550996100) (lf 119859854393360) (lf 8560280149878373056580) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 7084324435803647606824) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906414733) (lf 105014769303588) (lf 15906414733) (lf 15906414733)) (node (lf 2039929) (lf 846753699786424332) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049483) (lf 878307492130979886) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834157) (lf 864785691690139692) (lf 7583834157) (lf 7583834157)) (node (lf 51133398278219) (lf 860290894866645042) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 1062930883168108564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 13087146080) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 102261024473146) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 972885278027612228) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 945863679390810148) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 105559559241744) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 1004384090159480844) (lf 614467) (lf 614467)) (node (lf 139104127639725) (lf 1062977062656868447) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440993) (lf 9002983983354093436978) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 8117540285406610391122) (lf 13221666949)) (node (lf 33538124898341) (lf 7084369471799921393704) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 111063492804644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284712) (lf 882782497342423052) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140973577) (lf 981891933365026870) (lf 1140973577) (lf 1140973577)) (node (lf 1089971177395601554) (lf 94565516967980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369947) (lf 1004423675128807474) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 9002920916466635718676) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 85769423388688) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575931) (lf 1116998268758130752) (lf 4362575931) (lf 4362575931)) (node (lf 6912794663) (lf 1004418178912763974) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1062970465587003428) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 6715371533333206204444) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 1004411577950584844) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161132323242088) (lf 6936642379230459625480) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195245) (lf 990899676335603768) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 864783498371137576) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 864783493874843688) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241853461) (lf 129757338239012) (lf 6241853461) (lf 6241853461)) (node (lf 16846315707) (lf 9003001976861882023948) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 1116999922454822970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 864786793483468846) (lf 3825508373) (lf 3825508373)) (node (lf 1827035) (lf 122609640030264) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 93462246801444) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 864785690750451728) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 136347495825504) (lf 106115557187757) (lf 106115557187757)) (node (lf 13282196226605860028456) (lf 990902975072010314) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293509) (lf 1044928579018096682) (lf 3293509) (lf 3293509))) (node (node (lf 8486322024707295297670) (lf 774704905331245084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908953) (lf 105013292859412) (lf 1908953) (lf 1908953)) (node (lf 8389599349) (lf 801715504221143048) (lf 8389599349) (lf 8389599349)) (node (lf 3375485) (lf 1099008059235991608) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 107213926793232) (lf 9003056046445689634876) (lf 1138821)) (node (lf 57728185999369) (lf 85768350056476) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463941) (lf 972858889748545556) (lf 15906463941) (lf 15906463941)) (node (lf 7986798647) (lf 8117450172732132589576) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 981891932693938220) (lf 13624254603) (lf 13624254603)) (node (lf 3154485265) (lf 8043564137036567134252) (lf 3154485265) (lf 3154485265)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 7231925398996240449556) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14563860629) (lf 138551552344142) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 981884780768084022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1044940129527726140) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 120952453529636) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 100063074762768) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 972852292678778888) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 1044957723592818776) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 8117414167024857743410) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 13087146000) (lf 9003056050843736145988) (lf 4630585349)) (node (lf 129205167055019) (lf 774711501327269928) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 12818251812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66527500640313) (lf 990868890009763852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537246853) (lf 107214061436974) (lf 10537246853) (lf 10537246853)) (node (lf 7583637521) (lf 864785693971841068) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 1004410480989077554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 7748479269057321205780) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 138551552344160) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 1116994970223247418) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 1044942878508122180) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 1062957271447273508) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 6443089936) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 1099005867393450088) (lf 16980484269) (lf 16980484269)) (node (lf 3539297) (lf 9003074055346641010738) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764803079) (lf 107212853477404) (lf 9003002015344788996178) (lf 4764803079)) (node (lf 4094009381) (lf 9150404808059149271080) (lf 4094009381) (lf 4094009381)) (node (lf 6241853523) (lf 122609640030244) (lf 6241853523) (lf 6241853523)) (node (lf 1153058410180968664) (lf 7231970430594467725324) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3422724115) (lf 107214598438966) (lf 3422724115) (lf 3422724115)) (node (lf 3825623077) (lf 1135001672419770412) (lf 3825623077) (lf 3825623077)) (node (lf 6510321693) (lf 1098983324385181746) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 8707809040083765051412) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 783718697226534928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 117654187327566) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 1099008059235991588) (lf 3440955) (lf 3440955))) (node (node (lf 30239724216359) (lf 8043537106642709839900) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277897) (lf 972854491702034444) (lf 13356277897) (lf 13356277897)) (node (lf 16577896691) (lf 747672307484622856) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 972886377069330488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972292462395396) (lf 981877088682983464) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129753983303820) (lf 92366493564968) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852499013) (lf 860285396503117862) (lf 7852499013) (lf 7852499013)) (node (lf 2072701) (lf 81367618846740) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 963877535526600768) (lf 10537312403) (lf 10537312403)) (node (lf 7852236837) (lf 981880382721572910) (lf 7852236837) (lf 7852236837)) (node (lf 106390194929471084095537184) (lf 120952655151160) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 990885382684229668) (lf 8657838145) (lf 8657838145))) (node (node (lf 6936696433977169445004) (lf 94564442800144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 1004379691844468744) (lf 139100906021037) (lf 139100906021037)) (node (lf 16712016101) (lf 1062960575552520266) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 8707836073776157229098) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 7895990175650529263644) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874094915720) (lf 801722103908155412) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 991349) (lf 882780298319167496) (lf 991349) (lf 991349)) (node (lf 3506557) (lf 8117450201319434911804) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 102265520603152) (lf 7969939303522319876164) (lf 1138823)) (node (lf 127554691580040) (lf 9298140883638609985564) (lf 127554691580040) (lf 127554691580040)) (node (lf 1810629) (lf 1044916484390510612) (lf 1810629) (lf 1810629)) (node (lf 16712130775) (lf 6936642381429482881036) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 107213927350316) (lf 13624369291) (lf 13624369291)) (node (lf 7583686697) (lf 9297942734051098345516) (lf 7583686697) (lf 7583686697)) (node (lf 66526963769431) (lf 1004421475568648234) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 8707664924895688933396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14563844233) (lf 117660831318102) (lf 14563844233) (lf 14563844233)) (node (lf 35737953558569) (lf 1135007169977778230) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 882808885621522468) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 963872580610506768) (lf 1269911) (lf 1269911)) (node (lf 4362575929) (lf 1044909887320743944) (lf 4362575929) (lf 4362575929)) (node (lf 68727060930661) (lf 1099000919121363032) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178841) (lf 8560172053591711318066) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 756694358065217564) (lf 9003002008747719229510) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 6862972514117985091624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7718232147) (lf 103360468844580) (lf 7718232147) (lf 7718232147)) (node (lf 113643749955258445145505848) (lf 765688906225369100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 94565516820524) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 909832140035276850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 8707709960891962720276) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 138551552344176) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 963875879816708160) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 972892974139195428) (lf 3309863) (lf 3309863))) (node (node (lf 1319069) (lf 7516979216) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1004400582834143244) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 990895278289027128) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 8707908156658962727000) (lf 11208302727)) (node (lf 7315365933) (lf 8043618178033072422952) (lf 7315365933) (lf 7315365933)) (node (lf 6241804357) (lf 120959097602084) (lf 6241804357) (lf 6241804357)) (node (lf 8389615675) (lf 8560136003903971360780) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 878307492936286266) (lf 10403094675) (lf 10403094675)) (node (lf 4094058517) (lf 819750797209681966) (lf 4094058517) (lf 4094058517)) (node (lf 14832853149) (lf 107764957872184) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 9003001981259928535060) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 963862685005709328) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575917) (lf 981902372954128470) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 1098987173548294214) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 7748515307749944885286) (lf 3375425) (lf 3375425))) (node (node (lf 127005338443943) (lf 9297915703657241051164) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143175) (lf 1044912086343999500) (lf 15638143175) (lf 15638143175)) (node (lf 16577880275) (lf 882780298319003656) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 1098993765584617528) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 92369916395560) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 9150548923247225389096) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262711205956) (lf 1004410480183771174) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 70926889492573) (lf 972858889278357524) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838659591) (lf 105564055928896) (lf 5838659591) (lf 5838659591)) (node (lf 11363716799950563344404) (lf 1135002771931267118) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 876645) (lf 129757338239032) (lf 876645) (lf 876645)) (node (lf 141304157634752) (lf 846774590507466788) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 8117414155484147122316) (lf 819750793317302288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 1004393985495842824) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117020816129425576) (lf 1098989367538212938) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162443) (lf 846774590507515954) (lf 3162443) (lf 3162443))) (node (node (lf 7046766631) (lf 9297942725255005323292) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 846758100181942292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135043461982863588) (lf 990866690986672136) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3441023) (lf 8707755018878469062716) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 105557613084688) (lf 9002956971651933814852) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1134992876326748188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 1098983322371915796) (lf 1810573) (lf 1810573)) (node (lf 16577781975) (lf 747674506507878412) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 819750800632234030) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362444841) (lf 819749697698054188) (lf 4362444841) (lf 4362444841)) (node (lf 1777879) (lf 1062972119015325738) (lf 1777879) (lf 1777879)) (node (lf 139104127525053) (lf 891794094777892884) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118757994446996) (lf 119859854442586) (lf 118757994446996) (lf 118757994446996)) (node (lf 8120705081) (lf 864793388271534138) (lf 8120705081) (lf 8120705081)) (node (lf 7047258181) (lf 1004413780731969604) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 990895278289027108) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 1135009369000722448) (lf 1237135) (lf 1237135)) (node (lf 140750441922720) (lf 1098983321566609416) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314407980) (lf 1062970465587028060) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3490139) (lf 9002920932959310135346) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 783715955829489692) (lf 8117540281008563880010) (lf 10000343173)) (node (lf 3020251173) (lf 783718701655769128) (lf 3020251173) (lf 3020251173)) (node (lf 133605361377491) (lf 122608700391460) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 801717703244398604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 9150548925446248644652) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 972875382422962226) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 783712100156669968) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9298140903429819285568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 1099000917779185732) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 1044953867785797668) (lf 3309873) (lf 3309873))) (node (node (lf 319523) (lf 138546787516432) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 1004406080392364044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 7231754255613330292744) (lf 131407344877742) (lf 131407344877742)) (node (lf 3228009) (lf 891820483057057848) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 59926403915789) (lf 9297996775047603634216) (lf 59926403915789) (lf 59926403915789)) (node (lf 5570600981) (lf 127550328922148) (lf 5570600981) (lf 5570600981)) (node (lf 16980599019) (lf 8117540246923703418892) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 102265520914490) (lf 14161207443) (lf 14161207443)) (node (lf 7852154901) (lf 9150422825756193669166) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 122608834625592) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 846767993437601828) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 1134999473395925008) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 1117010363386036310) (lf 4094009373) (lf 4094009373)) (node (lf 108807751488355205487820840) (lf 1004418179181199434) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 801734195918815274) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 7084324429206577840156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613961) (lf 1062972117002059788) (lf 1613961) (lf 1613961)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 1098997064119550008) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11342520453) (lf 783720904101576748) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 9298140890235679752232) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 1004421475300212774) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 1098959680723779604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1499287) (lf 1135012670153392192) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407757334) (lf 837769593765707830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 1044932977064558628) (lf 3252619) (lf 3252619))) (node (node (lf 270351) (lf 95663954444304) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 860290892048072712) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8255266891) (lf 1044950569250971730) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 972875381952938034) (lf 3359055) (lf 3359055))) (node (node (lf 2751766537) (lf 837755299040804892) (lf 2751766537) (lf 2751766537)) (node (lf 15772377291) (lf 1004410478975811604) (lf 15772377291) (lf 15772377291)) (node (lf 138554908754148) (lf 7231970428395444469768) (lf 138554908754148) (lf 138554908754148)) (node (lf 107214866432035) (lf 9002956967253887303740) (lf 107214866432035) (lf 107214866432035)))))))
set_option maxRecDepth 524288 in
private def p27402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a4246448b89d2122a183c391060d0c2e1c8830a8c0303043005085871e4212165c1c705950b160e382c48593071c164423b838a08ea1e4c3ad0791112e1d8844a890f13a4243448989d212221cdc38d073512f627384bc8973139c25c44b789ce12da25dc4e7097545c61d691709eb3127c7ac5135876244d2891c1c5224543f60dc90fca13b13a484e50d1838e4342853c391214d45fe29885f8a2fb14c42bb917b8a1217e23cac7ad0f291d263ee87489d0f04cc0b74e819d023a1a8bcc1b9073945de0dd839ca2eb016c8b781e2a2e71b6c13f81a8a2e3018c2ab83c8a2df030c0608026a2db142c00d81e2a2d70e4430c80ff06153d5e26f86ef09dd3b2615082a313513a0e741845308da11a475d4e839d06118422e8ebc9d073b2423a901688930ec42244e819d023a0c23a8f569d03118422e8e809eb304047ac5169835e0d24094814ea2cf118480c51658dd2138c8af84350f361e743fa87eb0f461e44880817d0905458e3748499099e36dc8b0c1b10f5e053c391c75f0e45457e096865b086a12ba8aec663067939d673a8f271ce6116c79544f389be13ca8adc499092a29ca8acc39101fe0c1a8aac1b1099e372e26f86e9220218c46e0c7a70fb71f743ed4db789be06c426784ee828f45546e08147029236da6e0cdcb028637028abc54d0aed45566e38dbd028a38128a9cec5204a115480f51519dae40ac22f904e8893177c2244f5b8262029c0b74f5989d2187c1e2848c9d0f3a1c7ad845f1eb1453e6108d8908be34fa8a6ceb91ffe117c7fa444981ca11228a5c4c9099e2d8a8a4c12b086a12b219fc38f067d451e0c68197023545162be808309f6087c3dc873d8eaa1cf28a1c1950346046a8a0d12f227f06dc0cb8172a27b036c225513ba276115c2278f28a2773cdc2318f26a273316c627844f18a944de02b81e4a26b139c2748444a26715542a886daa263088c19e512f836e046a896c29d15d13ff61d880db08913ce622f8ffc9cf3198c19f4e759e7239d422b8e789e7311c422f8f38a2570ec422447c18f821c363d0870ca253070c2a681e086830e3c1a05127871e198c1a05125826605d2891c591013208e2890c6df0bd219fa143c393050d447e1c681b90735447628f8562a237253c4aa829b12b5446614191178b7a16ec28c42218382020c11051158d8e1af432651138dc219fa888c1010915443e1c785d10baa0d0a886c1c1010e08823b3c7a10ecd442e0c681970245442629a869b0bf1441e34e85faa10f155c843510581da053a881c52f0a9a437a880c49909dd43fe37986a6a1fb0ddc379839ca1f7137c37684f0a1f30e8c29283b4a1ef437c37886daa1eb0eb427483c8a1e7021c10f50f1852e0ab44bd4125824a14ac2939030824b3cbc2918f30824304840c78124889b039422642fd87120bf2877c02f076a01ac876c7090ec543ae01783b4857f009c84682bf061543a6013812f0351439e3d290e58fd61c7a871c1bb21c3040409150df8cbe197428c41e38386078a843c1c3210d0e7e1c686f5073d43761c6839ea1b71d6c3d5c7ad0f55436602180d5004d435e07f81bb0245435632d812d0659434e273838f0cda1b6a868c5df01ca0b1a0bcc5cf0a3218542fe417782ee06340bc50c189f643042d050cf8a8e01441e050cd839601b43f2c72d0e131f9438450cb81b24326021864f82ce03ca325c64f0d7e192a863d0b10e5d1f2610381ca8dff1bfc3e4859ca18b1bec3b050c3840208fc0e550c18f8a1f8c3d850bf8b8a167285ec57b0b3942ee0db811ea17302d40ab815f035142de19b81a8a16b0ed42d090b38eca42c63eb87c8a15f17142b050ad8402072a855cf0d21530b747ef50a78c46042c18547778eee1f8c3b050a588363922851c7770fc61caa850c113021a06a284fc5dd0cda0b2284ec6230216122a84dc7770fc61c4284cc63b0c7e1b6a84bc191031e0a1c367830ca0f7198425c45a3811a02d22cfc5a309ee167a775c57b0b411cd628c85bf0ba21b6a06ac0d701aa06a2355ceeb0e690a161c982848d531aa435e86aa8e73071c83d47058e0a1ce23b9c7a10ee51dae3f187768df71bec3b54eeb8fc61eea3dec57d0af63baa39dc7e30e751e2e08081a88e031c043c546fd8dfa1ef23b6c6fd0ed91e263bd87d70f110a061c98280a12b1f8c39a50938a8a158a848c0db01e51c6e3d487d50e35423e0828109004d42360838103004d422e07e80fb004d0e761c6839ca113198409a84b8a10f018c0f2508586d206e41ce4b058e9a1fd43f34a4f81b20b1a300c6c50d82089414245fb8c0214042fd4a47948e0c7c188831d149d291e5238b05062629aa523c3150642291a71dc25304a208fc71d5083838609e411950819e820964716507f9e9e096471a507da0fa113c2318fc2a0fb3f1422b8fd2a0f703642ea82c6a0f3063c0cb8174a0eb06dc07f8122a0e706440cc8174a0df11bc22b8fd6839706f40e54f91a0e641bc83a8f25059e3e42839d07305ca0b341708f02a0ef1b1435e8133067d41d616982e91ded41b683688f910420a74453506da0da22cc14c882ea0df41bc839d07305b20bbc77a50739e2a0b547c3507185360ac44bc506f9e0a3ddc16e8fbca0db0a6c1588812a0d71b14361906980b6017c0d4506785360ac44c15065808603ca831c45108c63b2a830c1b50731) (q (ReplayFast.packedGroup 6 0x494e2688150a4a33c8c0ff8e08a32f13448cb524f8e7a1a128cbc355232d37e66fc820d03fe3c426fccdf90402374a86cc08d038a4362926c60b05fd420612c82531c49392e72582511e25417e8408fe30c5a417a840c6290c5e3f9a731d08104a60944731524b8b321a12924c10b091d491e32a918e825f182431940e3825e05ba06fc0e301be06a2922c175224a04c411c5243871e04cc0d4524182660d0291fc1b702e548f64d590671379480607c9200a477484c7c85239811a48e28f2d1e5076948e62c38236a3970dc48e5523786f216bc91ac0b304e548ce0998e7893230c444c852318baa17f2917c12b099244128e7c133239d48b607c861103161d2c17e522b818607741435229807a02d290fd21f02720b0a913c5350bf14896140819f061d487e868921f0589488e2c78238a443195434051fba3f6053a90fc5dd0971427e363909f0615483e266920ea43b10bc90dc7830f514866059836d2249485e183861d05914856059816ea1ab0ae486a521381b20b0a908c10b0919483e889873d23014836080848ca4170abc1548a32a41313bc903c73d0cfd463e371918ea40b45bc143520387620ebc25b52018c220bf28ffd0dd0d7e1b048f651fda32a05428fdc7210ea1465e0948657232e05428fcc0430b4547de02180b48e3f134438f51f5844a0a128f9c3870e9a1c0c19680f523e30adc18551ef825612ba8f5c1d305060a0436791eaa3db074c14391eb833e0c328d9c367236547a638c8768a3cf1da41da51e58ac6478e37e8762a3c300fc88c8026a3bf1cf427751dd8a6217f28edc0ff023d476627f850f0bf9475e3ce87a4a36f1c843ad51b3a36e088c1ce818d032246ca8eac6c92335474e0c8839ca3a3077415d8026a39f088c893432f82520cba8e6c12f0262009a197c355065d472e0999126a3931afc36386a68f9b1c643e651c78c361b6a2ecc5d90db547160dc9124a3871d6c3d584f2a36b04cc8da51c18b9e17f28dfc2232336066489351bd89a246ee37184f0a3731bcc8bb51b784461af436083410332466a8dac2232367466c8d8c6c906810cbe32b832ea2eb161c11a478b89d21e2a0c2c0f101de009a05bc0b7030a45d2898c6ed226246028d7c6fd0f8d46b60e68216a3570a0414385bb047146a63998768a34f067c08d51a5844e164a8d1d08d061902fe05f8430a34319b425e519f81fe0c2a8afc5b522bd4676333813705820d0a8cdc223050946663cd871ca32f1a048cac7230fe1464e07f830ca323015c0f1518fa26213c28c6c54d03c5462e09a84baa31316d42175187a18e16828b9c1b122e5461609f866d0975460e367848ca2eb0cbc10e8284a2e746048738150a2cb436c278515f817610ba8aac12b0caa10d4257515386ce0b228a4c655095d45160cf8122a2631a0439ec7cf0f491c9e1da87670e4d1ca639e8728a233014c02a81a8a20714bc2bb510183764372879c6e309a213ba3a9c7530f5d43c607285df059143be006801901e543ae33f85230d01430e1c99172a173010c85c50b58382451215fc391057d0e8e1d190b4a12f18248b24dcb8932372a830c39322313b261d190ee8ff7070c8ba47f9893245523fbce8322a51fd627091488fe71ba488047eb853e3b223f4c4e122bd1f8e1c991308fbb0abc87847d78386440a3eac3a321d51eb62c090f28f43064c84b479f8a42430a10fc1c1043d0ff61d383fc89e3137c27843bb874a0eea1e0c3a507810bfe1c482fe83a306fc0e843f9874e0fe2195c38706551d7e1c2906087330e141cc43b587460ed21dec3a507790efe1d283be87870e941e1443d875210f2256c4e1095910be272842e8e4b1d7c392475d8ebe1d723a9c75f0ea5062e3d6818a8e431eb439047858f5a1e123aac7ad0f3d1d063aa87408e671d5439947198eaa1c62387c7550e1d002e3d0800a8e2f1e8438b47d38faa1f4a3c1c7d50f051e3e3ee878e8e8b1f743a247938fba1e4a3e7c7eb0fd11e763f5879c8f1b1fac3c647b58fea1ed2381c7f50e051e6e3fa879a8eff1fd43bf474d8fea1d323a3c7f50e8d1e663e787988ef71f5c3bd47158fae1c523d8c7e30f611be63f186f88d771fe435d47b98ff61aea3dbc7f70d751ed63f986ba89f71ed427d47b38f6613ea3d8c7b109f51ca63dc84fa8e4f1edc27d418b8e4e062a392c72903151c0e392818a80171c0c00546f98df2002a38fc1b109be13c43d287eb0e3e04a40a787e90cae19fc3d187f50e9a0b7c1964331870e0cc2194c38706510cb61c3832c865f0e1c19744af89c212ba240c4e30901120e2718482885b1394216443189ca10c21fbc3a707ed0fee1d383fa87eb0e9c1fa44ef89be13ba275c4df09d513b626f84eca0c711ac8314f57836a3d5a8aec38f22b941ee273907aa26f070c89b511189d2444273cc38f1cf144f61d8913ca30306cc87d510d8b024432226c5df0899427e0e3909ea1ab0e1c86a50cf874a433a844c4d921110a0e1c9828285130e4c1444233838a08ca11bc1c5046d08d60e28234896b139c25a4405875e1012527c1c7149d0c261c88308861b0e44186430f87220c3a222c3b108890d0e1c78342867b0e3c19e433b871e0cea0f2c1c303c907860e181e083cf070c0f34239838a08e2841c09121050b0e0e382c2858f071c16344478762111a0efc1c303bd123e274848e891b) (ReplayFast.packedGroup 6 0x2df60528beb19e610dc1678cc896e710dc01683b48f6707fc0e546798192028221bc7b30cf210dc5d4803507be30ea3d9c4370cf22dcc0148ba8886f10dc33c92c5191d10de6478beb24e22df40528c5d0b8a146c1c8839300ae079c29e8509253e31040f48679000e0004002803917ce15843dd86fd0df60f0423d8ffd189a10dc22b87b318ae15ec20a8c4696fb318c210867918c62ea401a8b9e8cf32df433c8c8f883630ea389c28f054a2b9a384c7130e1201b2613c51b17d617142ce823d048a09646ab8bb097e7171412c859c97db150c2b04b7d97da02941c9838d18ba2ea4631851b16fa309c2be824d04de17145498aaf0b3a0a645f987ca96fb029462e85c516fa07a40528c5d17d64a7c6208d57047a4ab4623857b0a36150c2b091af0b392fce38b92b297db19e45cfc41918752df65f58679014a30ec938841b16e6317494d8393071a083488d4679876602945f586791a5e31741da87630dfa343c6174679876602945f5929f1a5e31746208b730a86013c10687d50ed21d8c38786fd00da158494d85c50842318a052cbeb014a19e461792a917cd19e6052867917d51ef65f5823d1aae094411f8c8f1762109c64e4679a57619e45f982db194519e61738bec8a57174c89540a587222fac1c991290422029433c852b05d22df2295c679014a0ba433c802d0f7a0294295839117d60e4c89481e919ae322c8d487d48f7b2fac1c8839307c2064c89482110342048a33cc0a517d60e441c9854d03ce005c025912903d208440d08193173e30d433c9275187519e65b98529258a0ed43b4870f00da4a6c0b391f70842103420f823d04c6318c62b87bd0cf20e8a5cfcb730c9e0f8461d8529258a0ed43b4870f00da4b1c94d464f8342064c09140a587222fac1c991290422064c0d09275014a0e4461d8cd71a761ce41678caa814b2fac1c8839322520844052864f16fa2e7c39c82cf16f5193e052852d07222fac1c9912904224b142a681e7009607a465c40a587222fac1c9912904224b142a681e7009607a41c7838d16e630bc634864f25362ea4036870b0e1e1c543b487d50a4a318c9658c35072e09544ca80a512ce0d542d789aca59706840c9869b0bf64b2632181228c9f0e445f583930a9a079c00c800d2592193c61a52c987222fac1c9912904224b14963c40d083e10846238c5718c615ec292867b04ae0e8a962c03b005e2dca960c5d30a31323e11e823f1aae323a5f6c2cf25762fb2954c2d1257630aa68dcc8f255a346a94dc0c9175147a693f81ca991708f411f8d57191536ae107802f2551332695d8cc89aaf0e3c1c88393046a4a6c1194d2f9a5e148428f8c3a9a5f34bc2968c5c8abf1bf42af4d0fa53e310493881e924e618bc1f48c5099a7143c2fc4247a576091c61d8c8999560b3c66b4247848e4aec6158c89185d333e2e98ffc99130e3c1c682d305a20b346348be7186a1a6c1bf837d0282059c11e82651752309c01a83b523d24a1a123c38f071a00ec960824705aa0b3c6448cf9199e334c1be823d04ca09a40e587310e2e0e3c1c6837d047a0dfc0a08c8b250e2ee2667c69b19a532e695483b499130e441c981e903c249c427e8509191236ac1038b9e991308046878c6f8d3617fa123d2bb253e333c6ab8cc9048e07a4103927116f5091e123803b1972072a123c38f071a08f49478c89048e31bc6534cb98a6a1cb437e92730c4e17f42fd85d30d3232e422b8cc2a5834aec16e82e919454af60e5879f047a4a3c6444cb1a5764a7c1c8839305ba00ec6588ccd257a077c0f492c12587094c0e552a5809e01ba951d29f071e0e441c98d57256e4aec6158ccd00764a9428392bd03be07a496081cb047a092c95152c183d2150c95fc72d0dfa42ba95ed2a50a0e00ec1c78393002e015c11d8b7b1912081c958824b03954a9601d838f07220e4c0f081e703d2005c02b8b7b2562072c11e824b25494aee1c7839107260b141618509257300640f352b7871e0e4469d92891955355e1c7839119624a246ab52b5811a08ea959c08301412e1e94f8391072614f42a181e700ae2e1a958c7310ece1f52957c04f25514ab61c783932557164404c823aa5531da4387806ea54f079c28482ca8fcb1f940e552a584663222951c23519114a862e687b0a53f0e441c9929d8aae018c0f3529b8a0e005c0f35293810a4a4a94cc54307754a5e043858107f54a5604280a2a5271cc438b80a2a5230e3c1c880e50bbe0b2a93bc38f072649da947c38f072645d2946c16706f54a2e28d90bea513175416252878106028a942c51b0b8a159a941c7150e5d4a062e991dca4ff1cc43b383b4a4fb05a4832527b8d3217ea93cc69f06fd49de0468232a4eb0f8409152738a864472642c081024531ce1c7838d0b42028c337814106fd31be34d837c9847174c89e4beb97d631bc61182cf18e52fae1c78391058a484c2ea8beb190a0bcc611527187220e4c937c05703bd49b61c386570f6948560c88199242946a68d481caa4d707140e182828bb317742ec52698cae1a028fac02722de47d2933c285050e089c0eb8518a4cb130c32a86e3036246f41b19206a43b06cc05d921d09e5498e0dd839aa4c304fc33684b8a4131b8c904525f8252195c196525d86de449a92dc6e3098613c292cc3730739495e360906b050d495630880f905fd))) (q (q (ReplayFast.packedGroup 6 0x28c38c91e69a67161c2d84b9184a2313a5bcccf31abe35a422b8d1e8f7f33cc508841907b60f7c1e587bf1abe358c2278d688f7f33cc6998d35089e364c5c88d4b0a3600a42a18b790f7e31a269acd85171a351c28d8029009e34d469d8b798ef62de269dc70b00dd2de638a8b789a6b081c6274d3399e636346be8da1172a353c28d804f0a8611f41e086fb0f7631a2665c4e7099e134c56085af16c9332622b844f17fe0f6c6084b79a1622de2630c0d905912de6042857b0dfe0fec5bc8c2784be313a5bcc08516f130662ea8c2697b3370431b4a11942234cc5ec8d9b199634d202cc05921e9284620b8c191b0228446d784591b35306627384e9142236bc6878c1907563182508ccc914220f6c6c74a119422068c0ca849108fa354c1e781229a6b115c6c04c61889a31821d1c525074534be2738591813216442024d2581b234462ea82c899f31a7426e4cf58cde1372665d13509d2343c60c85d31b5e1124630c2df19952d6627484e719992cd62ea85fe942333d427484e717b2366c5088b57166a343c6c084a708ae35b42038d32966b068c0ca8c19023e450c23883e31a6528466cd86cb0d8613a427384cd0982133c68a8a11166a106c2108d330d4e33e40b38c18966b13a46cd84c109ce133c50884cd1a2a06540ce817102ea343c1bb8d81166a113c18f8d8f09462d625ecc4171a6633e460c8d0f1b0211746d78cf509ce102420f841d1ada2f646d4857b006a149463084dd0cde1a7468882610745346e25185fa98c305ac68882e118c1345627484e709822d6a67cc47508be36bc664ccf31b0132ae3f280729947328c5e88cab196311446878bcc99572e9c651846b17a1328e6518cf9174d328e5ec8d151956343c5e68cc919621c3c3e18ca308ae189c93d8bd49a2b343c5e6845d17c9343e27484e719ad33e623a845f17ca2f34679c5d32269335e06d8446999b0ec42264cc984022eb25e3c69f02d613725c3c561170e01b25d7cbaf178d32c6274811716de4a940378bc7009a2ebe8b88bae995700ec5d64ca38a3e13a49398bc722e2424c5d74c9d8dc61a1264ac66d027e0d02647c1c30429322e26f84cd0bce1fcc6e0863298e7478c2b04c69841a42ba626c05103a1310633084b4986b02140504c2b826a12f2613c33305910fe604283f8877f150c02783be87f315ec1fc42218afa093411045638a86158a60fc6232491301e019802d1b7d2ee65da82cf17712fee0f581ca97cf0e3c1c6816b17cd12c6258913c97d714c42e986430bf92f9e34e837e97b71a645d8c5350bfd2e7e398876717012e1e14e81d0970314b401d83b496ff15f42d04b7d8eba1f825bdc1e1187630bc5d4838f071a2dec5bf8b7d189a117c5f3816706fd2df65bf8b7b071e0e345be837f02da315a5bfcb7f18552dee6158b7b16ff0b3461a4b7b98562dec6268b7d18ae1a741698c6896fb11c45f3870580861c125bdc45d08ae31a434e8c568f3f13fc669470582ce424221bc7050ed107860f08c3b071e0e4490982c517ce175423a8c68848f0e3c1c8921283c30e3c1c8921303c24a441c78391048e301c22e9289183d091e0f09291071e0e4417982c50baa117c6c341e1856e0e3c1c89213256e0bcc5fd40a597d64aec052879f03c210dc5be852117d62ed4655842119624a8a052c79f086e091c0168b8703c22df429080a5173e333465592b10f7b097c0e540a5814a1e7e21b8247005a2e1c0f08b7d0a42106420d8407082e2e7c6668bb5196e330c12f857b010a072c39587310e5e1dac38b90b116fd091e5f592bb048d1bfe04284a707f5091e5bd8b8703c210dc5be8521048e1bfc65583b50ed21ccc0e5879f257a094c5c046ff848e07845c3843716fa14843de8419080e072c6668cb70e5e17142bd86fe848f078421b803b006632ac20d8bb4814b10dc5be8521014a091c5f54b7b83c22fac1c783910726141c28781e70032015c1658b7a973f4aec5f54b8183c22fac1c783910726333464e8b990476015c00e92a696e7431c2ce41e183c2106c6458c41086e2df42908beb253e2dcc5c381cb17021cbc8588c270afa15ec64a92ad1a812e1e5be8201086d2e065be854316e6322c62084370a424afc0e54b7f87f62de605184cb1dd52dce5b98bdb19160784620843716fa148410081cb0e621c5c2038d6f010a028406483df17312dce20c81e08f7b0ecc3de843683c310dc5f58b9f03c208f46ab8b73047e2ec25b9c251086d0786620843716fa14845f5929f03c2081c0e587310e1a1d9c5b992a51a2907865cf8c41086e2df42908beb071e0e441c98b870396323c0f4820505aa077c0f0927117722dfc00b8507170208ec1da8b790ed21d942be80830e3242c46394b87988210dc5be85210e621d9c1da872d0dfa2fac5be8b87086e14845c0927103d2335c1f48d250c5e158a5cfcc41086e2df42908beb1916328c6648b8124e207a40e5872f216210845cf4cc996fa2fac94f8d15086e148410381cb0e621c349524ca39916310421b8b7d0a4242b421b8b7d0a4249fa647c43716fa14840528beb039607a412392711731322e21b8beb059e322a3dec2530f79310621b802d006600ec16782dd1772310420d8b80988302945f586c507221b4c1c9805703ce335c67c84fd0a120f8c32685fc973f10dc5be85211a6a42fc2be857b1a35) (ReplayFast.packedGroup 6 0x343c1e6825b170a147c1d28059081a312c5ef81bd00760ed43b087690ec61ccc37e8c7918fa08146738ce1194a33dc2bd92a098fb0164274915b223931e6361819503d2072c86e823d251a2f1a625c6cb033a0cfc1a18bbf82ce023413191f697672dbc5c28559089a096c5618d251a1e2ecc5df845119cd2efe2ac8b6f170a1134561825b1a1e34945d98bbf17bf11446274bbf8c5e147c02c803b040a47925d9c51f18aa364c676803b040a0ed43b4873303960b841258d090666325a5c2cb6f079a0edc2ac83ef170a31d461f4b8596de34a41e68559158630fc6878d2308fa0f341db855907de34a436184e90da215643268cdb0c5e08140408a7696df15645b783db170a34e412d83db16de30fc1738cda972317542fc4b8596de0f6c61f805907d2312c5c24b6f96de31e45c88559176600145d682e1177d2ece1738b7585c630e25b7cc79172231f45ba83e916dd2dd628f8559005e11340028ac304b62eb45ef92b103960b3c1258bb717660ccc6924b6f8ab22dbc5ba82e7000931f663c820518f931e65c8855918f22ef263ecb9118fa2eb25d3ccf30ab231e45e64b91972211342ac8ac31a1e2e9c6274b918ab2113422b8ac3008631fc6408cf1059e0b846638b911a1932060218cf902d22e245e34c7f808630c462d8cf902d230e407982cd01b230b263ec55918f311340024c7585ce0f7c66d4c6984464972226cc6918f211341738cdb19e6117c673444d98f231a422682f31a7d113663c8c6901d213a42738475229e0ec42268c7498f331a463c8c3f08ea31b263ccc7918f733cc6274c7998d231de22f8c3e98d3105c1ed8c6898eb0b6c6684c6998d233cc6388da508da3632638c47308ce365a634cc6918df119c22d8d7898d335f422a8d8c879b0f34602c4e91809312e016852118d2094c3e187330f910f3663783cc983b068c0ca811c975f0dc43524b9182ce2e2606c80f2879b15640028baf158613a46878b89079a45c45c88d1908ae107c6a74b918ab2001420d8bae879b15645618d0f171200145d783cd18ee115c20f8c80879b31e42128c81079a113c63f4b7782ce47da02cc53d0a8a150c5c88b7700b2307463a8c4a983b15142a18c1d18df0b9c6254b918a8615140d184e90da215646258c6f172231ec5618c1d059e31d48b8830d0e7231c263dc06701d2450a63ac5430a8a15640028ac3175e307416782e1196a432c6814c6f85d230725c4c4e918fa45c46a34b7789d22e248b88b76989713a466f917118e92ebe2748bae984b42543834c1d89d230925f9c53518dd2e9e6878ce7059e0b8465d90cb1a09096e002825b08422e9a5e3cbc7059e0b846544bc799aa0b54652425b800a109c12d4ba799462f0a561c005174e2b0c2108c1c973b139c047840495872fa40028ba714222b0c20d8bfe9587148401d83b50ed21ccc10092c28b3f0b1c1a144399ae6129c6c2425b994610645e1400584b62fa412d80050812316c21c8407187d10e66878457189d096e002840b000a34bc04e826f1422001c39790b10e621c5c12880330a42102421c8da1193e4acc0648b9d080e0fa412d84631b2510e627385c5217e167c5638ac30afa130c64d425b9a72324c2be90be800b284412d80050a4200cc20e80070e621d9c21c8417076a34e221cca110a4200cc12880070e5a1bf410085c5087231ec2b044398af6021467a40a389ce2f1a003c0330a420944856400584b62fcc051841d142200d46878c4b000a105c6914005882e146c01a80070006001468f8d350af6096485f87c50ed61ec421c83fa9897105c69c491596460a7456c40a384b6028c20e8c6681472fcc12d8a110146343c62785c50b2a027427484e718da096467c8273157a10d456140a384b62fcc12c8c4b1422146c68780a3082e15ec04283a71422146c27483b51a4634d42e585c5217e1f143b587b107f610d448a40a38af6021427387690eca1c640514cf589ce1cc43978717014742c405185a1028233d20e8c545009a07ec0e847c98a421f226a2c521039533e60b584e719f131162c38238984b15142a18c05984a45c46224bdb8baa2f6a5f9c25b180a105c5ff80351422147c1da87652162107460e857b17e51efe34e85fe84b7096c3df8c151a8a308460a846f17fd351661083db1a83119460847bf84b61efc6a083db1a1e351422784651b1135166cb84591af131ee27485450a8631ec8b88d449a831efc12d8d411a1e352c2378d889a971efc12d84571a83343c69f84591a4534d627485450a8631dc8b88d18999745c41f74c8784a2315263fc4e918fe45c46a54b9189d2321c8b88d5a96f309942d847bf84b636946878d7d013a1efc21483db08a636323dfc7bf083234b23dfcd0f08ba35f221dcc8122e2353a12dc09d142233cc3df8b79074e02145c88d7d1a5a147c01a8429199611446c683e9172a0ed43b087690ed61ccc12d83fb087210ec3d886f90a8634d46a7425b8a6a15e462d8207039608f412d85b10d36343269ac4e922e232041ea804d1729332e0de8c5a97232de4042809d085235045c88457089e34a46a983e919962e1401484571aa6021469a80a29aa7094461f4d3588ae1c4438b876b0e621bfc27b8c3f1a6a09440e54d35840a336a5c8ccf31a462e4428f8035199634d26a0c08519e6129c2648d231722147c69dc0351a6b)) (q (ReplayFast.packedGroup 6 0x3dba6f2c20103d6379271dc20d03ea07fc77142599c76096226cc4d923154bae37484f2a5d30d8c8e752e7a3be3272972c5e90dbe493a971c0f9090536a61af8da8a49f13446b68363249d1aae35591aa9b5317a46d452dfa5be274a970ca89054226fa8b0d16109e13bce77982431c694b7e4f382a1128d3d364db82a1158d3bfe90582a3249139ee3748a8698fb31f473d8eff1e994b7654382a1137938de96e8e25047e38da96ec25104863b9a77fc2df05e63bfa3b9c77318994b6e37184cd09dd4b6612782551c594b5e268835d21b547d614691f4a5ab0414225430f832e0c3a969c98f054a2c0a8b2c6ef22ca1d7a968c6ed09e54b3e37684ea9cf731f473d4e8b9d1608fc73f52cd851a47d489ac971226a2aba92fd25f03514ace3e08beca2871bb48a184f2995700b4655528386b2436a1e1c5470785488609f813708952a9e040821a8217042c1864969954e0ac44b4471b807647a2066c71b019931362a38c4ca3fb2a6415889628e27038438950a380664acc94181ca82f704ac8fe922082ab428c1fd415382a605ec0aa4037806e072a965cea507d63712963c129258b03b48b152c39b9a0fac76c527ba4ea46a26d4c4d11ada1cf46d451cf89a235b4873815495272a4c15191ce952724ec15489c294430a2c5108a3112e20a5454951a98fd646a493d471f8dc61c7a95fc001076946be18a8988a25746bc040912aa57b0a9c15489aaa5770c6c58152b794d20c64526512b8d82440489552b19dea0b7c73752ad841607cc771524992ba0aa454351b5968e0c5458151afa4ea4924895428d851a0a9c154829112f544ae3f591ae9c67017c0f24dcf841207cc6e7425984b238ca867c08b219d0a2e14582a905220a8c4a747eba36a1fac153912aa55304fc1a152a780c6078a6edcdcf03ee376a876d0ed00e53b866ec81f51dc14a8e7a082451dd94a8673d85c51cf94a7e79f85c51e81494e02691549c673bc41218e328d57030492941d18a8a0744355856084b309641228e20a5370e645be8636a523182c65a525f8332497c140428ba522256c1458980a5230a3c1508a3e8e270cd4164428d8e2626a41468980a36b46d43f5895aa3cb0ae417e51afa3ca4a4404091aea52346bc924c573043546be36091af249134d663f8d34a51b1b7c2f48632a4ff3cfc0fb8ee0a4f72abc8d7d1af146147968f292758d8244028f2d1e524e9495e92b8aa106222ac293ac6c1220249d404091a8a4eb086c8d450cf82ba02d2510ca21052e0abc4b047738e6e1dcc8674a21929a0a745105267805e0e8a8e1c1b52385497e19b80952355496619b8238a4af0c5418f8a98a4a70234140524b86d628d2905d20b12e549268808aaea1b73d5c86d875ea3871bbc8e1875e8f831f040365247809e455282cc62b20b148e6558922d856225ca908c01d016947d68fa829d0536259a8faca8d056225828f3cbd909e547962b991a8a3c7074c8c951d18e2e30d28e7c2af127946f63058636a23b44745595155805e45528dac2a5054229a28d7c2ab12e146a68d48967055a25328d4c2af0562289a8aac06d21da1f528a7cdc109e5450e3d487d30b8d44d614c8a92a2570aa44aa511d856225d288dc27b0b7d2b462f885ef15a143d606e82c6a18f00bc02681d1184a01b2639cc73076942fe85f825704aa38ca85fce2704b23c8a85ac57b07452e1e02687610ed21d8c84a870f0dfa2e1a857ca6912aa0aa451350ada4d647d284bd11724cd424e271922ca113071c8e84df9849a42d215fc515057d2ee60f08bb889db13042764dbf806a0ed265ac6df196936be26192469b531b849254d9b8362494a6b1c497212d1c7e1a8871e9aaf358c6ab4b9d898a2e723dec0330f7934562668d149b1f14947754d878186495a6c0c36d2369347e26491548feb13243fa47f389be1fca640c24d1a3d041e0838c808f9300b43e44c078076301a6b9c35524bd35be1b791ce9adb06c48de47ad83821eb23afc6ef0ebd23a6133923890af139c84448439ada210c474834910ad210e1a5835d108535b646a88ff06aa211a6b1c295051e216a6afcd5f051a0a4c42d4d5f90ce0a2c4434d5790120a2c4064d5386fa0e0c09983429a97147c3ea4d398b8a28c269acdf903fa082c6ed4d1f810615f410f4d1982d603ca686c0d501e533d6311921099e315242a586da99c313448984cdf8372496265ac49919150bf630582fc99630db41118c94995302340448284994713c490d8430993f0b9c1758dde992f065c0c781708b13162420241098dae1b3c2748109091a324e02e81a8990307641864c7f80ce08246fc4c7d98fa3eb41798e9498fb0b7416d8ed898f31764164425b892e096a63ac2b905e9312e05d85b508613076046823897bf1b0436486a097671bc43224ba78dea44025cec12b089913b624987e923ae13b25c2c1b1029d2dbe0d9925a889b06c40a843cd854e0ac44b7425b8dd204ba02ccb6f00b233cc12d83cd17a235e420b8559000a116c6c643cd879a096c02c8559089a03a4002841717a9113602c84170ab22b0c5b78059079a0ecc60e8c7518b50f362278ba704b7106c02ccb6f079a0e9402c8559170a147c22680051586096c6878bb317be2f4462a8d931af233040de803b0b9a1c9c2bc857b173a358a5efc559089a2b0c0028b8519622ecc2ac844d1586) (ReplayFast.packedGroup 6 0x182418f881f10361b3c88e823d0b6606c499c8519134215e427991430f4e1e8c3ed877f0c6202fc2f685e90bca0ee48604513a0ce15242ac817d264a2bb4040906d0d9e1f7c24f8319222204841e385130086036c055802693174ba44d647df810241b436793231316447408380ff0fbe4a6e0538185225d1f7e37584970c1218dc3f0875d0fbe1eac94d93051b6e2512982d30526770a6c49f498ba646125c059898aa673447405580b1057d4cbe072844aa35f4cbc5814991932246bc4d54991863e2642338c7b50ce218c299bca09266b0a744f6533396920a7457553318a5a1c6a1e1c05107854b5e4c492d7131d4cbe14e8ad2a64f1b8c65150ff86ea43fa8dbc35b06b2252a4c5c6e9264e262c8db87df128a1eac6db46eb8dd61b9c4d4532d905a0a6c40e532b85322b5a96bc29b12ed4a6e4a3929b135146de14d92d7128e0d648db52d7a6520a6c96b8946a653261414d89bea53706bc94d532792f624fc4bb81af0c164a6a992c5830b7d4c8e571923da47a25f2576caed26452b8e571829d05322ce2896d067264e1264576d12d05624c92571cae305622bb2993c49926474c8c4db523d93460a6c4d8512d96820a645795067a47a419c5a3829915f1419e833912c8fcb1f940375325853a2b928dec1b525ed262e31b91bd0c12262a94dc35925354c8e4bf829b134d4c8615c87729edf13447b745138a1a144c2df531f8baa0b1a98ed25f16460d3c504531b8dd21bac5a0529b8dd64a6a98cc04f219b00b486652478a4a491a98bc58b04754c362648b3ca5bf2d24504835516453d768ff8f5c94070d1c1ac835b14054b4e0e2826ea4f7149c65551cf8362473a740c2771d0146de86d875f097e1d645ef87db2619052e0d78359260a46dc0a5525f86b20d1c5005201a4020a6c1ac835b13ed48061ac835b143d462e0458089035105f60be927aa16f03b454947b78dae1b5413d827d24bd1e0636b86d526124a8c85b4611801a003c06244a985724802217c09503510c6624f920c82fb0f343609101051a1b3c8f1817d054a0a9c4de898f2102126418c82a721020d5c3af87590fb605fe30586e9262d05f689583cd0d824404983828d25be445c36791e304ea07a496982a9257a26844c489a709320c54305838909ca1ba415486c90b6605f430887810f4e1edc96892cf02fe06c425f842f128a0fc4254918b134905f618a860b0dd216cc0be9316a5a70f343609101051a1b3c8f18b4716824b4c4d48499062a182c3748de30f4e1f6c98bc5ef0c654ba60d892e8a62b127c5715313893e4382988c19906854c3e88e88bea61b178c31a4e6b9cd6091473e530b960a4352984c58b046946ae00b80c3235542065a082a5136d3a261298eda865306c409492d10ea60ca2725d0811c950bfe129823f1d1105f63ef87ab09e605fc0be82fe96fb2df43af5307a60e20b415288f6a60f0a9c154881ca5bf4b7c47c82a5105d4b7e15382a910410a7e96f88f9053e21e296fc2a3054e21a296ec80b055221e2912c1c50386071c9124a9395264b7a77fceff25b94b8697082a30552257a982c1af06b20e6289ac49f2221378e0d984f2895707fc6f143cd89560f34360910122694c0e24c84cf25070c7c94152fd8a12143c2df52fba4620c2a976c359068e277293ac5f91f2148e60c6839ca3bf134c8ef51fd8dbe47f264ec4ef24121e9c3d286b30fb61f3c31885c5193947f60d88ab6a3f704a41a79104a3eb160c2d8511d8386071c18450e99b8218d255bc36309a217a497684ee8f0b15242bb47739ae60d5409491fa89570f34360910123e90bfe3ef87d90f0a1d1c218877305fd0f361e6912b24f612ac4b88ac703662adc05d8895112e445c36085b30d9e2b34374849909e61e9c3d1877f08620edc874910123c648345578a9f157a0c6430850e9958e25c4566849903661ba427987a7112a225c88b86c10d9e44048f18aaf153e0c64308849f15792aa61b189de92d3422c87446118fb618442f1812e8d470754032443f87620eb44468c1f11050f3621f9275079a2ab221fd27b087e12ae36086cf0aea4bea21fd275087e49ec2dd85bd22561b3c91c896925fa478c8fe84ab092e2aa4158896a8957182c37684ab056206d418c896b25a21e9c3ed86110bc618ca255c3890dda137c36485b312ce2aa40d980bb243a03e496883f10f4e1e8c3c987b50e06120c09384ab086612f4555443fa4ea10fc24c9238887f49d4376927b0b7616f489585b30d9e48e44b492fd093e478c906911123fa0edc21f85d30c164c0c18c81b50d921b048e18cb5068a4474351841d0d494c0e4b38aab036602ec2608ca2a5fb4bf41588887111214628ffc3b1075a121a44cc1c70762177c28c47a1a3fe074c3d048939132226c28c48919122224c28c46af863246f2308c61101f21b2436787930e921aba980c2df1df54bfe7ed82011e1949fe32d812d095d18e631c927e9ebb423c2464639840218e2357c483240210cc15b85e08c7307ac7ae46358c721abc31a52fd901e203428c520ba4162b3297dc4a30c994be609a8170a5df17a437492eea5ef06c44a252f589aa12ea979c5f125e303b423c52ef89d64bb63d387a50fb61f3c31986b322414b5624692d5090d4a8e04882369dc73b8c95151df8cfe46568ca814e8657195c1954f6fa3be49a2771c23f04a6)))) (q (q (ReplayFast.packedGroup 6 0x14b45fd406d805201b26d5c04d1b551ca62508072838307043945165836a4592779c3910c321b6a71ecef304a208fc71e5069a0d2079a739ce7305e60b7474753718c3e1232911c339244539ce73982df1df14dbe2f885ef12714db61418285018607922ebc5db0bae1b6a9b5c61b0db6176c24753698a9a0792582c6df0cae0cbc582867e8b9f17442e786da8cfb1954263867ca40f1b8c26685f10cae33b690384ea99d333b467481a8a6cf18543098518a6cb3f4c7ef845d1f894d8661a909b07f14b5630c91e2976715a49b0465d8cc21974363849d176617d496a83c521bd4d8e3768de2a6c315bc86f50ab8de21a8251fd0ab1efd01ce30b848c80e301cc000807085370a6c51f895b053229a22a9c5530db54d6e2f7935a929f0c542f2429ba6c20ac414d894ea6c328e414e8954a0a3115c2379050a6bf03c4077839322de06a40988184a6bb49ac013916f00ae0a1a9adc5f1151529ae535895d05622a1a7a9c1eb03fa3d4a351c0750d454d661d783ab08514d5e2638435209d4d562d88428a6a703fc08d4cd38a6a334c2d853518ba611129a7c9bd054a2b32558cab1257a2d1a9a6c4fd0a0e16c29a5c3790b5e1aa29a3cc1d268e08e29a4c5850b61016602c8a10a68f02540ba534583fe1ef2959c04f0b8a146c10692b2a68715ec129928aa6730eb499c5341939629b41aa8a5286970d2c50f4a5784f6295a502c4cf0982281299fca7b150a132c4e84ea1899e3a826dfc5251b7d358e2608d62a237162c88d532f8a5a4cba8dec59523794c6e373931a8f7b149c3de44d98cc21362085c62302154a9e2ab92a6a4670dc491953398a9e1462999c6e909dd431e3fb8e8308d611447684a5780ae431a3d6c12b0252295a394c5810e521eb288dc55122353cee0da81b113953a8626089ce9c77114479d4de59d3a3aa422e8ea09bb738ec6f28ddaa65f149428f8f4aa05b1484293852d2059431e2a881e283f707ec863446188c211d422f8fd688c33f342308fc2a523422c09150ed8faa00bc876518784be461a91ec5df265d46f62928124a32b09641e640df81be111a851cecb08ba3afa5c2c12b098a2e12124c24921452b8e1d683ab07dd2ade111813306da0d02289c6570252144a3a9c09d04d51a0632a812b099612ba289d1950d01076e6b68753065d02fe28986c1220202fc0be86cf03b62b8c8cf8ab70b5e2bb40d99067131617a40408c9d261e0c7c9994c9d8a6a2e42571c51302fa16bc36091010bca419c55b8aed062a182c28985830d9e3274571854f0b7d32764c581b319152ade360910103b6144c0be923d2671076e360910120da144c2c1817d0d9e2adc8c9919f057a44740ed4ae38922125c9068ae2956f05f4360910115da17948338ab70a2616bc18a81b32522262a55bc6c122022adc8368513017e05f48de8c9d267316bc2f653378e8a31d2987cdfd01923932645c6e9191546b604091aca4bf17a4900c6e9092e453c12d5143832e067c04d908a922b262c9008363266d144e360910120ce05f48a18513261e1524360910120ce450c2898aed24be4cdc99c8914a4bf0a64158925f15ba4b1c4f9530f8d82440457681b313164c3c999c91506a24b4a17ec2fd03060cb2987c1b305320ac41ad8add25a7195c96b45138d824404836817d017e4b4c8de930f0a2546f636486d50d9e06dc099836d248205bc19f822901e203bc0c2908b237a490a289d14302fa02fc3678513233e4c96137833304e5144e36786c12202419c576898b264a06cc36485e5062a144c248849715c602047ac9111221643442df858b06854c9614c82b1063e27cc8d7c49923f9262e4c582b12665450e360910115da05f4992923d0bda152436091012286419c8d7933982520d3c962523d8d8244048a18aed20ce0d4432b93390d8244048a186e909be16cc367926d0c12182c91e85e5233e43c499ec49f21394ce63f384cd22414cae32b8351036a4b5a992c6c1220241b40be80bf25a61b5c36486d50d9e4c942f68c9d036e04cc1b6924102de0cfc11480f101de422c0c281a9237b016c8c992fd058d327683385e915da1ba48de91af09a20d8c99489a9225a3272994c4d109324a0a992c17d017e4c3e1b78272a35f46bc4a353058102084a96bc5e7093213349045143a286266a39ec73d224123be24788eea5370714135525d86c626b28f3d0f1183d15261bc86c90d82136c2a441db83b616b428c51afa67625128a1d071132917962f292d6965b0d3c1a88a0c960f0d8c5964ab7a65a20424c5d33305322bea3efc315160d1bae74d8f7705b63c1205fc0bf154d17b699489ac8bcb46bc158932a8af30d142a4c5af0d4d144e3749337156e4cca18cc21b042a01d40f340cd819a13c205fc6c1220215242ac86cf0ae6419c05f8319062a0c7c04091af020e2bb4833831f02fa41b43678315261e46bc07f929b266e02743678315063e46bc8cf85790a264c8a2bcc6cf093e4444090910b113243c4074858b25d24974999451383661ba4304849709e61e9c3ed85ef0c610c6605f906715da06cc2ac86cf07720c6457143b98dd2182424b91e686330f4c18c40bfa0ce41b42b98549013a05f436786eb0a26264418f911d020e03fc8cf8081135225ec576929b128a02fc91e849f22220484885889921e203a42c5925d131502fe2a48559092e) (q (ReplayFast.packedGroup 6 0x1e943e790e50b6a06cc19886ed07560ebc214836309ba23b4272827507420ebc1d891a111ae195c19792d711824b5447e4331836623e41548889075e0ec42ca85af083a24042688363226236bc32893a085f706cc47c82a9111221a447680bb07560ebc05982fb097e4e6c21488f10b5e130c48042fb81661bb447685b507560ebc27887a30f4a1f3c17d842909b6135c48088f10caa17c4889834506a209c6138822311ad0bee3a680b311da13942ca85af083a24049cd88f10caa36bc1a2907323360a1c14288d703a608741c3812d24da0cc446082fb0e054e9e1d683b10202127c244526986aa49a29d2c8f9055e20829c2c3af076219849c253a389ae4e6a9d0c4b511e14e7e823902108ba41529cec0b308514e6e09a9202a0ef41dc8bc4efb85de3bea9cccd1121e2038483d5395836e490a97cc1b725f14cfe7988fcd05ce3b12960c2b114cd3a86750933ea55b14d496f444b8bae112a8fad2ab08513a1e1b68e868b0b1614540518fa14205c24e3c9c913ae10bc4e34e73836213148b0471189a206c48c743398b1e0ce411d41f78e224ab40fb4b959ce62e5251ed39510ed16164ac829d14790f161d683c5258247d22c1c5830b0a1b6a9cbc6c105054e5643382b110114e4e1a88dae9d2714d46284e779daa39dc16e8e92a6ef0ba41709006a41716b42d485189dff3bfc905534f937e0aac5a453478d7e437299bc2ab16814b7e88b85190b0e0a12729c6bd0bc10d76378864c86973c741288e5286934b7c1a48a0106ba2cc21a4c34906954cbe112826ea5d7251c14c89f2a5cf089c13652bd9e523cdc22f8e76a0b3193437885fea05b1b3c360864c9e5b40b49978f2f0a363cb282bc5f30bea14625b4c373223d2d9e79f862b1e852cae82c9056962732a49144a6b96ce2c4c5b4842f165526ae4d58a6aa45b06dc9af811e935748b415782ad135548b64de82ab168d2ac6558934f257a48b2592c36316492906520829d12b94ace24c849314ed4a3e7e184531f9949e676284651d7d47d630b848a9bf344ac8fa421f8b0e087a4c0c50f1bf11f760cf82868e331f744c087189ea723dc157881c93030a5414989a88e3326041558ae683ef1c4476e81f71e211c461008f52846b09cc046826c843f311411a8091050d020e01a808301421c4438c873b0ed2087c27b83b4a3d3082c0fe8f3ea3cf43c485351d18202185c250848aa38f06c426284f0a2ef15347d15129a18a2e0287dc58704ce3072875c1b325d53e8e07f8e329d133e8c16d8e889f47094c7d74b95972a3cc274cc1bb26a537e6113906080a300a40284de583ca44a402d82849b4b074c1434da189460e926cac6192325363624a86369afb04a41aa815082f7132c0bd4d698dea45da6a7d1e7214d34be0d884c521f6475c2574cbd89fe143c2ff4c819902257c1588a6c99030ab415789ac84ef09dc64049fd94062cb44fe4c518ba617fa606c16b24f106961c78391181a36540d292891979069662881a1034a064c0cd82cf19d13036628838f07220bcc16e8c0d242632f2696c3750739331e15c8f768c1f13a48e3460d813a366a197c74d09a2195c094832f06aa49b493490eb1b3618343078df8993741e483981b724864d1a644c03f26ed316e0c981a102391e363c687a498770dd48dc4c15a69a440a5eac4fd0a1217fa217c35105f908ce1198091085d11862308de48ae315ac2b8851897732ee45d44b959ce63e6c16d8ec496e714b42908fc896b3141c27f85768e13142c28185768a1b143428285768877186418543cfa39a05ba1d2c0810241078661d81e1191109262938b730f7906f68e8873081a3099494740cf807e34340ad90a08017002c62d405181924aca005c00b00a2106c696405180a22e5429680d103fe1c6a028c52d007603441f58cc723d1002e0058cc704920fac5ca400b887634b400584071ad1002e1248b95087634b4005852100a1002e5ea808504922e5421d8d2d006603440de81cb0e12002c5ac405187ca2842005c731079e353c1d28709019e002c02883e500b11c261f28004887709245ca8bd5087636946798d7d08be114400283ed1b1910ee23a845d182a343c6be424997aa00cc06881ff019209246b48085014210ec38442499a5e326c124852d0a4e34b42078da0887713a4026804f0875034674c842101a13a661288bd496b30bcc6d240d184a63682067c0d1019e2d62663c20114212d666638b591af93a4637192e698eb31d474c845d1d2131d623a845f1f451d0e09c80e685fb0c5415c860b0cae1b7c2f482fd0e861f643f38c75251a119c33f42fd8e8e1d3417e474fa66e1d3a9c8c4d1036248228f7c4c70fd1466626491ee8f3b132491791990fd11e463ce8790a71f0e4c2de86daa71b174c888538b808e03ca9c4c03f01e54e1e26a85fa827b04f49c34d0b820206dc08e4bf79a1633f42388bf6a70f04e401351a1827e46829c2c4d50969199633286690a31152e2a5861b0a31000e27284e100054e0e2378d8aa7031e6424d537f8eda4a621fec03526f21ddc1da408789ca1384043858107f94df627284e109be2d42001c76f0df61dec3b083f700060ed29bcc4e509c24de29bdc4e509c215ec1fa529989ca138c94c4007800e2f8a9bcc08507ed4dde06d8026a6eb013c1de53738c5e159a9a5c4db26950fee2bd83fa97f7) (ReplayFast.packedGroup 6 0x1b3c1414711974e4e9c46d842f12310d969d3891a82a30bec0d685150a06144428583ad07620544445889d09ca02ec1b287a111060e244488d6d0f461c4438180f501f2440444686bf091d1c461d783b1025604a444791a111090d9617d87e902a30bec25f82a9013e0ebc1d8893706ca054449091a111ca249c32b8711048a076a0a8c1ad0256054487287a516de249a434c44d01991c264658c1f12250bee41582fb105d13c61b591b885f70bec5d38830865f0dac6b442fb8dda12fc17d88070362208c27887ab0b6a13941d683b10e1220641c3832f101e21a43dc860b0c1221f640a8c1f104921a61d783b10ca2195c32d8835104e1bcc1ba923909790cbe3848819070e1bb425f82fb100e06c441184f10f4a1f3c87287ab0f4616d4272827507420a8c40587a1102a0cbc30588350f72135432d88268e130bec40391b3101e0ec41d791a1104e04ac1af92c485f7208c27284bf075e0ec417d881507121c2441886e90c1620bc2da87d10f461ed43288c2b104e195426d88348fa31ba42758497274e2092384c6f509b6140c010851119be42148bc880f0b6208e40b6825885f706e417d839f10610bee1d683b1183e209430484970dd21e844058321105e156c5ec84ea84e303341388ba7104620bc2da84e507560ebc41886e710d2156438487a1102a230443e83890c161ed43d187d1105602042e38595274e498c88081210852209488586f302ce125c901883505f613aa434c831105e208c434855b10161e8446b887d9056124441886e709ca20541c485b50c1623043da87a310fa13aa46bc08115c5230628a8025075e0ec432884b5104e196c32a8819106a0b1c1f9487d90ba20aa434c82b0a2a140c1d583b110ba4134813845d0bfa416a42ec4cf09820cc6403939b104d09c6066833104e120e641c892b0dda24ca41cc6e70dd2249a23fc42f11950cc623f90fd16d206e428a85030a220eac1d785b1073e17dc214839b0a06144487e85b127361454012836902ce0b24198457984720a0a23fd0fd174e4dba198c3ab076239d48a88e89113a131c4474271819a008400a8331013a02d48d9857904e220e423f8c3b10fa0abc49b447f85f611fa41cc85d04c621a223fc1ad08fe35f443282af11c911fe87287a51ada21d4157892684e346cc04e8271107211fc61d88ea88ff35b43d290e508fe22261a2926288ff366c5ce847e90731e84094871f069e20e42628b9d22e61c743a690d5119d20e61d783b11876248c88086bd096909c63d081ad2366027447088cb187624bc1388d7d0e3a1d3437cc2b91ae515e60108015066202d437c91b30f4221044228579187610bc42c4579974e2152198c3310af21be641c82af10a515e637c93590b2a0cc42bc887d111246cc432887906aa195c67088749113140c28885b08af31be49ac85030a2216c48d9857890d30ebc1d89203096a066436482848af30abc2bc485d875e0ec490184b51093063435e839c90033d2477e82d31e1d1be619893590b5e1be43f4c85d055e225a37cc2a125b915261d783b1188111fe46e812724050cc61d583af08520cc4281851108fd0cc619891b30a921b86429857991ca24dc38f89268a9316bc9ac43318f420eac1d78331085215242d7885911a606b45d38939062a24bc04093a70436246c2ac83b88a93140c288935908ff16c4226c6f322010fce379836b247239e2198c5030a220eac1d7866f26aa0eac1d783b1085216541388331240612d40c681990d7a1b241ce826505090cc68d986e10f420cc40d683f3123e23844658355261649a21f9c4f10f4a1f3c93488dd06c636ba198c84f108a21340d9939284e346cc13842fb85f6132c268891e85f7213c261884c84e31e84138884f108a2104261842f109a2154901818d073d09c626584d1123e23844659203085e06341cf892a829b134c266884e81d7399c0648e12819b208417d86c10d920334075884911ea0ec41d784b511e204ac0d688f90552222437684c509e21e94872814d013a09c42268579120109c647c86ed098a06b409584f10f4a43941b18d9a829b0eac1d78331085103ae1d883af05f61b2406684b511e223e441082a9111223b42d986cf01760eac0598ab70a9210a446b89010b2a0e1c32d812d0dc223d40d984e5075a0ec492d84c3264e36bc3d183450f361ed483c84af08fe23ba066c2fb11f2208415488890d921b3c47680bb09ca0eb41d884bf11ea06cc8c087a30f5e1e6c066884909ae2adc47888d7070e04b43f488fd0e49033647682fb11f2208405d84bf274a23d48c087a30efe46243d290e5036616cc3768ca30552222440083a110d2240426a85af11e20fcc0958271013a03340a6804f005603ac37c870700dd09c691791fb068a09c2434c14110424e94434866f1181444e08084889a5f185c8ff4b8581da17c48ef42fb90424e9447a82fb109223e437681b30552222443483ab075e0cc44608d2f085212fc26a84f111e21e9407690e5170a47ec1a291bf11ad34be1d783b1013a107c6978c4111e134be37681b311da16d405d84e5075a0ec409584c5238e45cc65187a30f560d148e491bf11ae0e1c32d87b90e0634bc23f88fd81ea23ba460c8f5109206cc1d783b1120213446b687a521ca230404e8d7d11ae468447883631739230647688f911ea21244808d6d0f46))) (q (q (ReplayFast.packedGroup 6 0x115480c42fd892221c418b887505fa244c9cd89110982222c462886d06260c5c1d583b11faa11447e3488b85fa21b46ca916d122e0ab40664875862e4e6c18b849107560ec4249891f086a0bf443a888b1b2a45b4066831d20fa3f52445c875062e0ec446583131faa12441d583b120f921c64458870910b113c75d488383ca0a1a434c287256920d6947846908a23f5a407c1b702de1efe0cb811e85fb020417e43178f7e0c5a1c2c385071603344574317862e124c49347bf8f7e20d4407485f923e4684470484584e609bc1b3823a906b1efc42a882a904316d448447bf89260c5e248882f062e244a3b9c2b1053a217a18bc773056e12fc2488499123245ac46287bf1096208431c8835010221b418b9164906b2b8c2ba8917055a21b2410c34510d11efe24c8919110a140c28a83ab076205ac3df87028ee7208441a8773108a212c26d888d10e2220c48d487190e22462446c4db1236145428183ab0762221448c85f70bce3ffc2288ff4910b35a4328891705622092422c7731042145428183b111362214446884508d211442ff8ffe9137124c26d884e911b220c445c493092a24aa442c493125d220e6b4887986b619423b9c773092a1dcc41a88718932244a42fc0cd11551dce0a088351042009400a83b10ee621c4422885f08a203cc7574871892624ac434cd6906b219423b9c4bf1232244c6b4865106b235a432886ef10be1dcc4888865825639ca3b9c1b1075e0ec48d088db0ee64e1448d485f87560ec422a846b1fd521161d583ad07623fac23e8fe8906b1244417c3ad0762444a410c025075600541d888211a321c0a410c5150a061efa405c25f1c911b8630c83088d5f04cc19d443d89c6138421e4639974e19421cbc6e1068a0e5c28a80250a06144428583af0c721abc1b8837906ee136426d82c91122223c328880b059e130486d46af8a2a140c2ff86ae8c7314540128503002a03cc31c85ff108918e600a802501e621149c286e106621454012850300420eac1d7869b0d3a17f4214922906de0b248b58ba71a5e0cc400d850b01020fac0f2863910ca21d479d887109da21b2357c515004a0eac1d7882105d20b3c7d39041204a0b245c0832506661d843578f709043145401283ab075e20bc7e282c917020c9419987610e762082417d0a91efd20867e8910d1ec91b861cb86e1104220bc1d88ffb07563fb4012801501e6117c758482f87623fec1d58fed0a2a140c2ff84db08ae4002410d00705d23ed2370c6e1072e0bb41708ea3102b009400a80f290270ec47e9480b875e0ec47d28fa1094e3e72370c397075e202c37082e11fa1202e1d882e11fa51b861cb86e105c20bbc28a850309b617fc7ef46e187560ebc9cd86e1094e223c05984290b5e247c26689228dc30b847ec43978dc23c74786839724c61942370c025075600541d8913b257a03cc0b58f3c8d5f1cec88644ab8a4a1f52198c33103d21abc066916d1dc207ac25546af86621abc156882e8d5f0cc415582af052a033445943b98a5a072a198c3ad07560fbc40585750ab20ec441c8331124e20bc4998de303661e9c3ed86e10d5e233c60f8917063e0ee2370c82f019a1944459828f112e1b84931433190160eb41d583ef0aea20e42ac881520da0cc4407c82b053a22ba198c331053a4d8c15488b70f4e22043ed880f0c0618248ff88aa901f18c461d85e911750cc626f88231062204c2da838b0522203c410885f259e0cc441a485f8f4e1e8c3d487db0fa6171c3388835987620d2410c6030c1247fc4124815819a0ac415388311056203c0da92d10f4e1f6c35788211029202e4058879053a217c42ac2b10199214e36386bd0c911b861b9837506ce1b8221bcc4d086e2e02422c3ab07623a0c812883d9daa117c82548218a2a00940e991eb22b2088c164474b91a6307c48d4331897e134426183308e071244863465190420334453829d11f113be094870287e713440d886e30926347c8eb84ee85f7211442c842f108109c637c8333073505465d3817c819b033413881510ca20fcc5b481b90a2a0be401282c705f643f41cf889d113610bc442871d86d241da17dc4db03720bec26b82a9126e249c4908361073e06cc32a92d712650fce28a82f9004a0b1c25f80210a22005438e885907e646e461d869f047220f405a82588e3b213c1d881bb21ba0e7c1cd86bf10aa0d1418a92ef0922125c888884a8ca30544066827105f6113432885030a222da42d88515004a0084288911f02da0da411c82c904b21be444146518a2a0094420865123661c4616486f88ca3214c154883c82a30334138886902a10bf62ba8ae282a305448d982fb05fa02ec48788d9174e1944217890c85fb05448d982fb097e0bf4328c1ad0a2a00945d382c90ca21be446888d3117a1b7c381c65706aa2e1237cc1bb01fe4d1c1854651804a0ebc1d88127025604a446e88bd097a03fc84f42fd8df246cc1d783b107120bf4093812b0252237447588d9097a2e9c32888e706c61b7c30591210fce1ed42da88e48df3137c272890885fb46cc0d687110f5e1f845d386f901ea03e43818365174e0d5417e8d6d12551c0e1d683b111d6239c46d83150c164a3424884888df30e24381818b0e3a1d2c3a886f911d60d8c88246f98df224e418a91e48e230e248d981ad0e4a03e438883648fd3) (ReplayFast.packedGroup 6 0x9e441740258036005426d8317004214448e58237019a4e1442e84c1054a223a00ac01b270a005401284c1099e2132012c84f0992247a00ac83101ee0bec00d80f511c213c432888310a2a009428183ab002a0ec42fe80f3063e118217dc2fd0dd21fcc6db81b3100d03de17d80f70522006c9c28435109a20c400d9385123e0bf494184f10ca10e161b5839c85f74e9c4128773122d0a4600d938501ea237421a93a711b5096e2f787db0f1e20c417e83a105f503de41880f70f4e4e9c42585ef04b503de3d1879b0f4e1f6c3c7879300364e1441882fd0742182424080f71006213c48f87f5233215fc356865905220bee318847908ee150c28f80390e4d0a462f7883081ef20c400d938501ee21342f787a704b71e3c17e92f081ef20c437482fd0f4e1e4c304848303061e8c3cd8025002a0ec425684af0afe196412d829108ea03dc31582fb07ce03cc76642fb85fa0ec419883eb209103de23a88310bd60bf43d387930c12120c07b84810fb636342a18813003619bc1d083b107d220547658dc9083a107c0178ec91a963b3c70d876107461ec404f87fc859700bc65c429190620bf43c9860909020ec41d582fd202e40641f383e9083a107c80d8e0b203a014472d425b85fa20c430487a70fb61ba43c984810c62150c3d1879b0906060c2578659095a15fc3c783a108f211dc01c851f076a1d843d880ed0ff9006e12d892f003620c42f386df04b60bec27285150a0617dc07a83ad075e0ec447083850e12468448f84c70cfa0a443f3887d08560b2c20e90448037096c07a83af0762006c263885e8037006c41885e70dbe096c17d84e501ea0bf41d783b111c20e1438491a1123e195433f87ed0fce1f6c43e928d0b7222bc18f80cc8037096c33a801b119621e412d83b1075e03d447091a1123e20c438483850dbe0bec27282fd072a033445785b90f721e5421f401b875a0ec460f88310bce096c28a85030bee03d400d8021075e238448991a101fe247c9ab843509ba36249ca80c506b60332148d037083a40e212dc2fd1062096c266814d0f5e1d743d387db26de03d428a8025075e0ec4440865105220b1c1b288bd2342231c932871d10810d96305831525190a4617e883104b613340a687af0eba22043288515004a0ebc1d8829123421c42148c2fd1062096c266814d0f5e1d744408651019a1e943e787ab0f464dbc37482fb09ca0d9435986b50d721954438887512420a4444743658cfe0d8443a838a84b74dbc28a85030bee03d441882fd075a0ebc1d888eb2342248c260814d0f4e1f6c12d8315063e234c3288c1f24c6246c1b4843509ba413a17dc83105f6179c48742fb81ea20c417e83af0762243c46c89090dbe468426f84cd029a24143d387a30f4a1eac32a87930fb61e6c3e7867d05f615243048327886a120c0c1914885f71b7c17e83890c1618c43dc85c112150b2e1d583af0762405481d845d2085053637484ea825b145401282c7246503d61b2814d01ea0c944188515004a04b4427932b0ca20b2437c82fa825b04b49cd847f025a4e6c41883650dbe195c28a850301ea17dc19282fd004a008428885e7099a4cac2db80cd059608ec7d58f73064e33b2096c4d7274e04b223fc365106216dc23f412d8b6e0d9441882fd09da244c384891f119604b43c891ee8b6f0eb41d88c1f0e9620c41b286df0cae145428180f50bee0e1c1d785e70b6e244c384891f23de10d43aa903d206a1ee421589088b6f0eb41d88c1f09db13b41b2865710620d4496b81b3104913b61b2883106a2358c32b92d70366209a1b2c0f5029a21649d180f5125e03d449188311ac60d920a6c0f510620bf40a685b7125e1ba40d884ec8b6f133c497414d8282053428a850301ea17dc32b883106aa179c58282fd27220504192801b0756142c1d885b7229a0dfc1c08395019a21d40f38e81115d16de0a0881481eb4e1407a431787560ebc2d7939c81eb20c407a89271242358c9d3891681eb20e407a891f05fa0c5c42681b1099e13b66db848f8f4a43948fd4317862e0ac441340f590720e1c41883ad0762138432d80f50e1220843dc8755091e232c60f8913086a4664427882b21fa2232247c4e11072208441887090f721e5417e843f825a4e9c489412d886a4b8a07ac83901ea196c27083871062358c260843f0c1604b43da87a30fa104b62da882281eb04b432d8387036613b441884e10ee60bf49b187af0f4606cc1d683b10b6e21543da8603091e03d439280bb0a9121562da85488b6f0bf49b187a30c161ed42da85b710aa22a2418c933112e22dc14e8830912f24cc06682b11061224e0da831f24011abe1b486ae91030d6c18f875e90eb1454012887490fb0ebc1d887b524da195442f48758df2454c9314871875e0ec43da926d0caa228c8d088ac8717145428185110a16224c1c58896905f1afc8c94709875a0ec4304860b0e111d2e27184e1122115261d683b11186307c481443f875a0ec443e438b91020e2c2db87b90c12182c21f425b8dd20bf41d683b10c66096c305874a85fb124441782fc862f43f432842fd90ea0bf444d892e85fb21d418b82fd109e009400a8549123e1324438489b85fa009400a814d10e12236158865090eb124c43a488b8de634b243ac91305fa212c0128015099e21c6079831707560ec48318ebf10db)) (q (ReplayFast.packedGroup 6 0x6dc07880ef05ea0c44524839101fe36548b581cd1a4a198c8e581330e321a8c2a4822f0352464496480588e330734899854d00b10bd60db8ccf10ae29c439290fd14c6178c07484db0e321d643a282f506ae0d1c515921914a90bd617a82b7246645ac52a871d14911c9687e8a63036a333c42b8a7114ee456c260831f26661ebc3ae87188e3b1d3c86a47198ebe0d5c1a38a2b14aa35bc51d829912ad1c460d992d6837b0944064802d037a4d1230dc48719ea186c16347098d861b040e680a5035241ac07f850b1952079a381c6cf0d82191a2b3c54d038614c431f90990b9e163c27645658ace13d42b24553805601ba065c0cb00e1153e2a785528dcb0d848904015802a48b2357c01525bd1ab600a92ac8d47005482b4685802a482a341c015240919f600a89808ceb00546444571802a15c2332c0150cc9152e00a854a827b005409e43cf802a0f3a32ec01526b9196e00a91cc8cb300545d94651802a1972320c01526cd18f600a935e8c7300548d1460d802a4a422fbc015228517ae00a90ac8b83005484b4185802a06122dcc01521b116de00a91168b030054844457f802a47822a4c0150ff5146600a90608a2f00543eb4515802a43da0bcc01502f1144e00a90de8a23005439a450d802a4232285c0152115140e00a908e804f005401344ed802a1462256c4ad20fd13ae00a8393195225a491444af84f609bc8ca44ad84a2094c73444838be2133433f447f8a4a3b221a9c1b106a503de0d880f68537119414d4271837609c2230c03b17f5030e06186a2861f1edc187413f8a2e04fa1dcc03b077110fe33092f4804b02340124397802a09d4011916e87170d542894389836245821a9c6e31edd0c3e2c5878085bf1b8c92742bf8712424a09fc61d057d04b61a38b2c803f007c09690fd027d0a4e011829305320a7447b4293a65a008a09fc1c5027e4c1c011880d053a225209fc26d0b5e04b200fc12d2372007c011813f110e0a64406413f827e04b200fc01f038e0714096915d00460a3c40b401f847a008c00f8013016a0a4c402829d10a10a4e1a9838a825b04b423f930682f70d1c1888cc6825b04b42308575191d04b623f80231abe04b423f817b072e211a0bdc47f087d04b6096847f02f6120c16f81290526235216fc47f025a0504421817b0906070c18787510fde0a4c46a88f30cae35cc37181b109a219fc16f93210bd222fc6ca88fa8527008c0e286e5035e0a4c94d826d10c621cc04e8595232d0c3e390847f025a0504421817b0906071418788f30ea6366a187c7210906008c149929b0c1a21ca096c12d02f721ec011847f052623fa096c1c7038a0cec099847f025a05ec1ad8846839f00d4943417b86c604b623f8023061e05ec0e7812d10b50c3e1878023117e0a4c430417b838611fc241812d06263d42096c1c7038a0cec099812d10ce21bc41b86e5035e05ea241cd5f00450c3e0e381c3038a0cf419d86c7061d11fe28b81c70a0a35a493a44618a0a145c2fc81c71f210ebe6ab80228757071c0e1915880470ebc0e381c50386008c140819924d61b241a188df0d9e48944648191105211fc4798461124a0eac1ba839f125a10bc494447f875e20a4158892488c3070c0e2926b05021b048e943af876211841d78f5310cd10ae0808728875f0ec4011842b10ee11fc24183af054222521d7c0230386071414083af19be0644428839d06ea1c7c49a442b885611fa241c1c3038a4e5a215c0230762070c0e282a9055e49ac14083cd0d8206448d98cdf073a10ac431447f88c20ec4404881d08fe2034151882c890339f41688f0088ff008c0e181c5236649ac14088170d8206441ce8cdf06ea201438f883288c30ec41ca843f947a0aac156882c88570dd441b871f10f50ec60e19304875f071c0e181c524d60a04364931111c50eb624c92da87570aa41e6438b838a0e2c121ce2704863ba21c5c23f04a238e20bdc1c504da09ac2ca809d02f5008e01188a5071622c21cbc0b325350e2e1588810827f07142d7826c8047071c0e1802322b2227a011cba7071604fc01188a10a2e071c0e288b5057210bc18a8f871eee3d7c77a88b922120dd41cb8f84874314340fb4397849621fa1c5c02311420d3c1a888b921fa20fa09fc13f089a22e209fcba70bd222d2011c1c7038a008c19d88490679008e1b3887f06d622e40e381c50d5e20fc28b80230a0a004c2ff80f301da17c4745412d827e04b2198c6850d5a1a0a18bc95d12ae125c4ac42fd8a9a084489b42fb8c7a190436d42a59d061fdc381883c853f15f4933429b88d2114c80c429188ca118c227901e84b7132426984cf16c908e60d881af035a269a096c1c7038a19b41a140cd8e320a6a012c26324450056066801505fa0e5401284a301020a7c1cb4025802a0bf401240f7899e47ea07ac0590c8d033631c8014804b128c19840218aea086a00dc6190619005600d938501ea20c417e80210a220eb41d783b1002a136c18b80250ffe238446e8819052208e437484c103664e9c81d90331ed61fcc46d85810f4e1e8c30487930f36120c0c184af0cb2096a012c0150036136c18b85150a060084288850b239608dc066802510560a9444840258036005426d8317004a002c01085110036472c11b813306e2198c1c785150a0606dc0968c9b02e603fc2fe90b90d4a) (ReplayFast.packedGroup 6 0x11f461c927d0682319c5d6822b04c228ac1088122825713a436881a307c20c348b8830b0baa0b842a383d7000a002c67986c309d2065434e839d0eb234246818d0508fa0bd4531812b1399151e36881a307c20c2c0df80590a6215d491843e1834606541d4c781023d06fe002800b037e1d64110869d07520b9c1678ac317e214c459a43a9837e2fa4110800500161d6434e83a905a230b42ea83d78d861b442fd87290c990ea63ac80050016088434e8cf3220e190c56182e705a2313c61685d50bfe14e463b4221844231b41758be884430b9c1748c20837f1b440d181cd061a06fc002800b0d86139c68787810daa1ec4110864707ae0f843db82e905c236246688d5b1a7e344c1d480d92426151c296816b01460b1c19984dd1b6a1724650866f0afa092c86047b78f021c1e6878c4f18da093622e8c3e8443001400587b10da2068c0e6830d0f021b542738117044231b461682e501b2484c61c927d066605ac0518bad18521374633836f06d6093492b42218da2068c0e6830d000a002c17482e119a22e8c68980d92426013401680a324fa0c94199806f1b6a2f9465087070e7608823d8c6d10346073418687810ee61b440d181cd061a1e0436a8d0f0f62313c2298c6c8f63001400581a3032a0ba41708cd11a2603640b580f30f2b00fc0914781800a002c39c8cf9178e30b41668c388ee7365c1748c548eb31d643b98bf505c22fe23b9c2e705da33523accc3116ea2fa23aac2e918591b5616982cf18d919ee62a82e7182110e612593308763161c34d8b7886ef15b427640f58a6247742848576800b03d41ee80f506ee113c22d800507b6106c5e840f586ee115c227845b01ea068c3688bff1a52336c1f38059039a30fc1868739059e32ba1bbc0f519e60ddc691847108c6302c6bc8ce7022e2e343aa8a1100b236ac6a5437781ea33cc1bb83dd083600145e6437781ea33cc1ed8c6e81eb1b0c36584bf01ea0ddc35040f581ea139c12d83b10982131c50d43b189ce096c50b84cd14250dde33d83b11a1e10e423983768873308423884388cf7116422b8439883234fa1d8cd8908de106469140f5887203d422d8c7b01ea0ec4638443981ea116c23982e719f633cc67340f581ea13a42738cc918164d44610837786ee3502201c1a3032a0fb408d43b1897e06740ca80f502e20ddc2398471083634fa1bbcac3184211bc1f08bfe84bb039c0d3c077004d03d612e816701ea343c0748005179a2eb422c845717ca2f0c02c8539039a2ef41d882cf176d03d607a84031a2a124c12e837702ce0f9c6438bd081eb343c12e816701d203d41b88403000a2f3422c81a71779100e687825d02ce0ddc25f8403089e11641f38bd11b2e1a6c6c9825f2271100e687825d02ce0ddc5e683e71af211946c4869b184e361207acd0f04ba059c07480f50f022f340028ce708063624232846f1af20f8469144039a1e1ca462785d5059e32ea07acd0f04ba059c07485f101ea0da421c8d0f034e100c6c4844f08ae365c1f08d3e8807343c25f85fb1a4a190c89c82cf1976113c66041a781d200145d68be5059e34945db40f589ce131c48e825d02ce0ddc11e81a703461b0c0ce86d106fa2cf43ac8311063e0c745878b6314f60c2c186810706660af40e681850136100c2b880f488731b540d381a3032a06746738bbd19f6113c002864319d10dde33d8773098e10e412e84bf032a06740b880b312de2b2c1bb8791955a0ac4563467b887209743688d0f0f2a0de41bb867b155a339c188831d153a1e4451747959a1e09743b984c708722b2c3c0837319ce2d143688311063a2c5c5428791a3c62bb23b9c43904ba12fc0ca819d0da2139c56080b306e60de40b88b3d0ee60c4418e8b0f14f6478c577829913651dce2738b650eb317c468786d50eb2113c673475981d2069c0d18195033a2ef46748cfb0c86001236ac5fb19f510e612e84e7099a130436a84390eb22b141b98b3e8eb30de41bb8aaa8dab13a42738b5b06f22ae221cc493098209741a2843906f2470c27386d106220c7454d8a2d23c62a3c14c896c8873124c26084cd04ba0d1427391c3063a29fc3b9843906222c4221cc4e70daa1b448f6829915e1097625f8195033a139c0ba80b30eb2097421c84cd09822b1221cc19d097e06540ba81730eb2097421c84cd09821b0c0ca84e706ae0e7459f44399a1e1e44682425d833a12fc0ca81750166097433d84390f23106c22b8cfe8cf713a42738abb086a2b0221cc75904ba0d843c0425d8eb212fc0ca819d02e6343c0ba80b31a0a1e442068421087219ec565825d189d1e462738ac106c22d923c0c4e909ce2d7421a8b648ee713344da4759897e06540ce81750d961b0c21086a68eab343c6918d79189e14b401d83b507ae0fb43b48ce71a8e2e34387804f040601ba3a9c4991b6d1d3e30c8d950c9a15348c881e3024241d4877474b8be2134c33f461b84c605942d143b1a462365439c41058c36041424443ab9c4a393416e8e3e87430bcc746429385261d2c1d881c307422022149c29300460a741d588cc85271d2c00f802305260a741478931112a0dd41b38935085e238a3a5cba705251cd676990631d7d1ca629885fe8e4f018464947258ade15a4276412b89ce29c4539812b0dde39ca38ec1b7228e05ba17aca730e4a1bc487e8a6310d6))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c2d8404d83f6002c1278edf051a389c13a83eb07a6375478c804d019207d40368c251899093e0058243051a09ec85f85870726007c11e81fb0a5e153427685170b620f9c20e882106963c743528f250de63c143168ab083f7002c71390bf03f6093c6ea8f210a3e032410690ec83f7002c85f81fb049f106478b41fb801642fc1f48f1d083a04662318f1e801707ec129824f047e04647b482511cb20a3413a823d09d63d540f5841b1fe610dc70483d31fee313439b870d001510de1ec84371fed13ae0468393003e09e413d84eb1c12494420d8ff307a63fdc027808d17021da4414870f1056154c75b44eb807a015c275922883f70464129824f105a3d54146900d04a2396413a841b1fe6157470481d183a20aa40fd44eb836e13aa416c253049e046411e82511cb208fc7b4841b1fe60a3413c8393011a107c8048829105611c475b482b811a08bc0af805f073920a68fb8eb705ce3eea2aec253049e04641288e5908363fcc5c087630dfa40341ea83e91fee40142ae8fba904f06dc3c548259f7a0bcc74d42c1858213b2410c64103f10d2e348851082331084128824f02320fac1ee83d31b7a301c7278e5103fe4abc5c0411984a2093c08c8b810076093c1288e57040220846de834b255e3942410cb810ec61bf44104823893225621a5c24f04a2107472a83d108c60d2a410c251049e0fa41ea834b1ca239142aec62f0ab9207601d82010a8615123e0c0812351151628f8c728487090c12082551c410a3e20c8e2883a301342a2820d005e147c0e8428da4c60a320e8c1d10ac20a3c3e0481997023fca08cc4191c9d044608881190351205e1758f24902b020414548138e1a01c2408c00d00864d4c0f3434ba5b20d2a406c65b0351202606c8026900f14e462845138de2144c35040b5852602d4402c50b2175200e18a8b008fff1a341f047fd8cca12d2122c253048a3bba3fdc503091105560198c34812f15ec0aa4093812e024c20147f787ae0b1a2c6c58d08091fd633284ba8fdb06fc350838f06fd1f5e73b82f305b63e9a0f6c7d71d0a07b475147d785b60b9c7bf47d1827604dc01345658dfa159233cc0290cf11ee62f88499099a41523dbc191234d1ec61c880ff03511d3e30c84a30de20d7432485690ade15d435181f90b761d3a3c0c54b1eb91dce116813b23620a123acc33321e11d5695b832325750cc62f384d306611c9e1cb82888e33017c02d81a88abb147c2a1927305461572383c20d0a8a2e1a36dc43902ae06a236cc48d00e6470236ac3110ebd1b4636886d51da211bc75d46d588ae116476246d1a1463b5a365c0950351191e30c86468d87195c1aa93908cf706e4099836902dd193613d93168a2f14bc28b93488c7b185c24e864c8bff0f541f4848c800b00143934567800a159a2a7c0050a9d0bee00282fa89d7001427545d9800a463a2c1c0050b05112e002844a8baf00149ca4015800a0052119c0050465173e002938e819f001406740df800a037a2e4c00526d516e60028c788aff001431e4547800a462a28ac0050bad144600285ce89d3001483444e7800a3bca21cc0051a19100e00290a087c3001467843d7800a17621d4c00524850e7600285b885eb00142bf4261800a4462126c005218508be00290b88443001489941f9800a14520f8c005213107be002851081ab001406a41bf800a1b6a0d4c0050351068e0db8c97023d06763208648832b015c108918c81471cb437e8bec80df14042bb405984be4cc2005c02d009a07bc03740058146016467d800519aa0bbc61840058146016467d81bf194a00140058c3105e62fd406c816b032a4e2c66d41958146016467d84e709d206fc6528ccd08ba339a02cc0a3037e3294002800b03461b442ea8195142201640e6830d0e720b143ac8c310d3a0ccc0f88c8d166a14e429a8cdb087233da0cac0a3037e32940ca85310baa001400585ff0d3a1d620cac531014606fc65285d5038e001400586d90d96068c3618195033a1b4467c87391a4a0c341a092310bfe1c6432186a3045e048c108874e837f028c0df82d5186106fe0df82db03f106fe05181bf17ea07e416e8005001633e40518cfa83f3028c61841bf81463352095d15b25662a0a051c0a3025606fc50881f900b106fe1108403037e19ea110c12b0a62028c0f4800500161b6436581a30d860674368878119f24474185830d0baa3494918871909da0d04321822f0e9d06fe248812b0346065436881bf039a0c341d441bf8256068c0ca80590a62047c09580a303d2001400586d90d96068c361819d0da21e0467c911d06160c342ea92311a4a1c64276874f045e0d02095c221037e04ac01f80a3063a0c8436886c301b2045c3248773000a002c36184e9032a03cc0b5839d1676124c5a1412b844206fc06c80a3000a002c0958c6d05ca30e40b580f3008e1c1a095c2e904062e8a051c005001604ac1108d0f037e03640518c4f18da0b9461c816b01e6011c12640a3825608840df80d905d20b846898005001605ac051927d01e636d45f2804704be4cc469f41bf8daa1d54668412b837e068c36880590a6204ac321840325f61e02095c1a3032a04ac074811e825706fc02c86d103460f84186854d223a14c418585d509da00140058cf30d9613a40ca819d025631546278be9180a33e406c8d2517b6) (q (ReplayFast.packedGroup 6 0x4d4c274470983760e3486b910b09d11a9611e92cd0526009400581bb2202084c2a68811219e1c240448b770f6d1a3e26b92f88cef13a4109466d982a1a548d4838d0cda3052335c66b0cce1c92336c7ff2205197652c8657150919260218120818f153438c80c68c6f1b9c31b46478a5214b48de8f4e8c8b0d0c33386768c7b11b476b44e98a9a13a2315ca0b062a27e2312c27b042517e636786c10c911766333866b0ae11576333834284af095c11945538c8219121cfc5830b61091633692a8804b0914012881485ff1bd431e42a9a3ce4272151ce610c563992122c02504360a2a11fc6f50c8d087e28885fd09fa18920a8d2b9058d0476347855c804b08f43a3802502a21762012c23d0e8e0544012811d0e8e2a9c10f828501820a0c11e800b04b20bfc01e8b130aa62ddc1b48ba7048a44dc37c80b521e20f8c2fd823e848b08f477f92e109fa14247ac85f905460f8c12242a3847a3b8c8ad87b90545087e0128285032204745538747073e0a8411e828503220aa41cf8eff25c217a4060800b007a154c2138b770cba1be40728c9d22a24cfc2388e8a823b08f408e821f0e8e04742ecc6f3004a176217fc00b047a09645bb82fe8bb30a140c890dc823b1d1c08e8025047a176437c8ba71d3205f406c8285072e010c12c45d98e8e0474012800b047a37e4142819101820e7c74c85bd96ee0a820b6c545037d047611e800b154e00943a38ba702fa0a14141805b03ca13f428480c1033e06ec2de825916ee047417f85fd01da2a4c0b683db048916f6005823d05521bcc346839305060a1402d851485534d346fc936c8393016c0f24025804a1d1c5d381c9154e002c2de836921fa0a3c970823d1dfe002c0b68c1d0f3e0fa43dc82a905470a8c7a645bd847a00943a38ba702fa2c4c0e481bb001617642de83808bb32e9c005836b051d01b600b806c8b334ac478a40258e8e09d4011800b047a2e9c0dd817d004a09c474c80ff245643742bf85d8804b1d1c0e48025037616642dec6f321b916665d3828e804b08f4005808d16ee00943a38ba702fa06ec55383930b320da40ae8c1d0a0e143c2d18625037e361c3db88828b47127c6854599847a002c5538747011a2ddc5d3817d1dfe00940dd83930b46003469a85990de60dac0df8515183a0a1c283850f033e189424f811c8b3308f454992e104a60aa43ab8599149a182c18a8cb48a2f3c4c28b8ea6851b1bc4273421f8b7a1a920e4c00b03921a3434a823d0b0e2a9c2d5874706d6311400b80c102a209d40118393037e0a1c2a2855503c907263a3823d00160a345538393269a34cc89581bb03920da4622821f01823e8c0d441c9954e4b8411e8747174e3bfc2f48d330a6a1654549875703920c8478a47578bd2002c1a282a904a6134424c8e908e8f08f455391a88a2b08840f242a992b20aa45404253836206b44ac4105a1a20412122c24508e611c481882531e610916122851520b91d0623886d088eb1b4423a9150847f0bfc73a823f04a614547ba461f972a39d436882db18e901b6006806c8c1f183c30f84ec8e6f200c5a147078c161c0e18a8c8a8d7739dc3eb93011e851ab60d987110d6632d2352c275004605f42dd86978d461c0a33bc66b09d919ce06490ec8bb31bcc1c0459b837610e2038c0c900e1158682f8b2a886f0c5418f84368abb1a5c0df455382da2c4a236c46b08da119c81545458c421874276454184ea008c1c9822d066e142c0d4428f8bf60a3c256453f827a12ea17fc2ff1cd50e6621b860b0c661f643a3925516720aa44d142a7a1020a9c1cc451785b63e1228ac47508e640a2275c1b70bb112ae10f828288ff161c27642519c9a094478a443793120aa458143998552269a178c0e7072d0ad60648e2c854308f46698e3d051f17c42f789c105522daa146c337012a311212bc3370351095613a802307261a542d285ab0a2a13b2106c20d0a89093e04880c484830904127900f0c5a400a127c62b0c5e401a121c10f022a06a2120cfbd1f7218a47da41fb8946192a08cc8210b61031e0f2865b0a1a06a2036c0190cb901360cc819102e5002e026841b018e090408c804d00160a3413a81fb04ae375478b8edf03ea00bc29287d50ec21c1c84a8f2107a601b20fdcf2f1bba3b9412183e703f5090e797802f1e5a3d2c38387d48483108402640c7809a106c026800b051a0e4c11e8421083e031c12082571de23cbc7a38279019611c473e40cb811a20ac8fb40c7809a107c20684210232002c14682751baa3c8c78b8f1b1e3e149401784ab0ec21da43b187650ed61c3c3a086fd2162031c79083d31e32013c23f82a12549031e2bd8c33186e08342e2856117da166c2a0853f1e3219dc33983d10f6a1aec78e87570f06032c9b98399056a031c2188b5309860fd208cc11904ae013400583df07d2108479781fb9e82107c2318f4683a339bc1788f148233002c1f48f1d07be3c5c026841f023101b66268f18809b002c0268255217e01b420e8e2f083238a41f384631c5901b600f828d001642fc121804d04aa38c40fd8db904aa0a3c12a827500da074470f406d8b0e09e413d851f041a095411e8d4b0ec61bf40368e2b009e2fb4154915480db0f442ab8e2d00da11a471a406d872601b20fdc00b009a09541ef8e2907d238b485f841d08c638ba036c5350d5a) (ReplayFast.packedGroup 6 0x17bc44943c58202183c1b086cf271a4ce2198c0b510560484931800b145e2e9c2ca80e914660cc44e190fd02d628d42fd87b886630d141e291630f4a04a43e78a250662492a101c047087102d605a91a882f7289c511817b144902d610190fd024220c4327910b104e41d441c882b0e06059c0b58369174e17ec0958649016a20bc51940b5816a20fc2668a8a8e07080c87e88310c9e442c413882b1ad217ec09584a9904a1cd2101c83d2352211c41590d721c6002c5178a331462270c5118a2b129a125c9b187a70e92080c51a836b144a0c5425442038c1606c438140b5816a080c2b04847a4c646a2421c06107dd21060dd860c907f414c79e825f1cbd20f65d391a8907320e48d4422f838a010c04692770a1608ba41cc8310376435c09190dd01fa1b049b48287144120de5198315144520ce5258315150520c60c89144905f1ee451a482b905646a2189c32106262a82415cd350376048c07e90d707934da40f541f58b9220ac10485c883d707d40f58dce85471514186420396ce097c15140cb8792032c10282028b1f15346f245778a6215da2c5c58b0b1e07c2101c2031c211a262b7863f0c7607e428887288aab17443448728890f4274843848709121554719482d883237ea415c1fd1bb120969bb8f1d05ca3d0a3b9c8251e091cd67868fb505de3f7a147c25b099a0a3a31ed0630c7a119c442463da0c621b439a446d8c7a11b2368c50f0ee51a3622d8fea8cdb089c2a244539e623ca42298f2688eb11ac2288eae82cb04f425e415d82ca05740d440dd81ba19b2239c4750da211cc34643e18cc60f82414cea51e220b6c7c14349869227f41b18c808fd709bc3f58272902b0dd413942a7a63e1754070c0e101ba0a9c16245b18a6a16c2408c00b03fa4cc2405c69b1d25200e35184dc8d774bf428843b187621aea2c6c58d0b12139a3ffc05714ae145627385148fd7088c1bf47d9a64a0b222d8ccbd0b610d868c1836082db0e440b647d7835209e400d47cd8c4246423c1c2af0f0501be284806e8f3f115c82543298652297a3cec4d114fd1e0e15689a68aa71bc42a947738a0216c23a5c74f0e951d8e8f492fe8eaf1d5c14b82af13091d5e4df829515f51d4e4ea8a831516076c52e474f8e9e0a5c15789828e9f2be414a89bc8e972904543438b89a60e2a384c1950e111d1e1c8874e8e83134c97946af86c61d2a241c6e309051a0e14986ae879f007c1e7457f836e15fa221c35725d9009601284428cfb49ac341465989fe19f2328c6590ca11706005928a8b3f0a4c2e0451985261462159c00b056507ce0f9859e8d4f06c4879446181821dca1e2c6e90ea5030e005846080ff03f4061407980fe01e41498026844307341104073878a01ca1d3c3631709092612f824883830e9c0e046a5869e1e7234ac351240d0f3600583cc84570bb41778ea8826f04dc115463d88c618f2236c69508da49e234ad021204a11cc75e463d88d218f2286c30b223a1432346c45b0e82407a31cd11d0c710d061b7823a8457007c11583408cdb03840d4461f986a1f3485e41f383e602922cfc61f014904ee00e813b0b3d19265258a85150610bc52c42c195ee2b5457a842f15b508ae11582c1067d04b60968b248c6b18246c64475a2a211d48b386d08943280c9a043d98856040425083d9024518b67e293311e19183e30781be8887110c5548ab286a70d541a941f583d6374c0fa8edc83d707ac0ff81fd1bc1154e32085530d0e06fa30fc1eb185d17266fa81ff1e1916f637485ef21d21d4a274c51123b912b636486a688870d6c1ac89ea841f110c1078f210406381a107c205041e3752221cfb91e0a081c6f64437886e2b2424a8aba886f12642498abe87933c347ed82071be908860528220876311241524399899e13344eb43618b924dc42764337888641ea153c38f03510a860218438851f130450b406180c204041e4425189fa45ea0bec6490c190356285802701aa047a065cf3f041e376205acfdd10163c32032c0650cb500961ab835f06c22832005c23d0016009405a80cb0fd62e9c33640cb8102009405a852f001608f414780cb22022e9c36086f31a660a1406085bd0f6d032e0128575051e032c8f5800b047a05f4558828501821edc5bb84371c6d032e01285750526009405a852f0b0e002c11e8d330d2a0a3c1c9868d07c213b41d8817d156209540df83d70426151406584370bde0942065c279016a002c11e80250a5e34cc34f83b10726109c065861e851f009405a852f001608f4966828f071a44040dd8ba70de6084c3a38709021e0a842a38b76851f34cc8ba836b25990a2e2a2919e8467067c0c887b707da047a08dc117042502d601283e7016a398c119823d0fd62e9c77f81bb004a392c86e862d0de645f425640b5804a08cc3f58ba7047a05f40dd828b001632a45bb80b507da0a3c08d9177050d02d66548b770169025604a9258851f0fb43db40b5816a00f40904233804a15d411982a722021bcc1474233810208f4005817d046632a45bb812107ce0092153c081054e392c11e8ab10466084c0e98436854f020411e800b02fa08cc6548b7715624c6c15380250ab20d141098121039a074c2488437093e17bc31a8b7d073108ce04086a5047a4b341c68025001606ec10982590e121d1c087823304e20cdc2744747a28e))) (q (q (ReplayFast.packedGroup 6 0x106442140e38b2a01041b98c3b06ce2e9c0dd931301c609a411e80e70832107415a40e789221074446935b01d60e642698a8481c70c5c1a940418b5e0102032c6a30c82173a020c0650082020401085fa8083019429a82930336498c071840f100e010421384230bf62ec45ea826b0ffa128c2ea8223119604b40f688cc80830194071880703360a4c09883e5008201dc1f184270bf62ec4135902d0baa08942f5850b01ce063408f40e383360e4c032829301c617ec251816f016603bc078826b11960e5c112850b02b505be032819b01c62ec42e885d50fc632f429a829305163a4c2fd84a317aa498c1c990ef025a079414d88cf0332234425c83eb03ee05ba14dc293221607ac46884b902df3a8446640e38336019429a823d052604c403b807d197a3a4c2fd8bb117aa128c2ea80e3051644dc178822502de142c01387431005066e93180cc826f007409b823a8263346c09040658b5e10640329263083a10843cf819b101e04c20cdd2630526232c098c46d0bb501960d383e911860a6c2d6879f08420f4420e8115021e22b4931823d00ca11b442d4065a4c61bdc149907302ea03bc2eb80f100ca066c098864d0b723e42461c29305360204931879f04260734052821b0b52231c88d88c28f3f1084135429b8946192c2b4852f083a0f742d488c505210a3e6e38eb5040e39c212dc29b0f3d07b612d828e82df39d419b81ed02dd234620984bd09b9233e03e81130871233678f8f8f059e3eda465c1b701e241e445c807702450a36107828c82df218c998816e919315d43254885859e3ec2404c1a718c23e4231ed23b034d0cde248863c827304e419b405b80b6221236dc3692389196614986588ce3071c404447f838a11fa2dec6df0ce1031e0e180c6843f1afc10f449d80861b6a039c49d00e5166e24c85bc898f0e342cd420d805e0832147c28f098d08666658218918f14bc1bb48c591323e4244fc89f0a023ff2461c6f707ae3e42460c1a7149e3e4245fd1b30e9522f614384ab033239e2341d34d0da21a0a45dc34f144922e632d8174916f002c4ec829d13cd22d68378fcc9167277c4f382b1127922c62348e3a91530f3414192cc8f231e444b74817872e1dce2db828485cb48ac0ee86cf0c7108ae14e899481c706dc0718f5b015a20120e8cf1526623f320d3c1a71152074440b8e7083a30b941718e7e834f1dcc11581d081c706dc38e8f5b01c601f40d3485d8d7e2172457c49310a1219e4338a5f069e275a28cd15700de1462456cd3522ae07aa19ec223067922ae0d992f691530b9c17082e91d71210e42181228b8f1b9c2e348a787d20f9c10d40dd81ba0b0a452c27b2319228e1589334914332049a78a88913f335c09a886e910b09e40ef482f83aa22123fdc0db0ff511b60968223105d0ec623683b0913b0e3c1614887844a221a0b7cf291f2a0b547f640cf819e05ba44dc75714862a2414e895e912f25444a9842f12bd17b64c585ec912b14648ce88868a97152c90642b582560ad44ae895f0f722562449c1ff2661224614180cc911f271c4ea42b5907e4cc415a8dd8911b27244eb869513a1221e1cb8280910b09ec2f5485f90be0d3c583487d855e21f243fc9b913762634217899890fb27cc14a89d290f71ba43194879a0ce1254991482f922a20ba42dc5fb26b6216a43bc0a7015a009a43ac6bb0bf921ce79c8fee868f0d1c4e44871819238d2437cffd19ae14243fa42f1850206640cf82f0810703ac7b98e67010640aa436c397050921ae88886d30915219e1b18866825b27f4501812c90cf0d444e445bf8b7e06fa431d13b1e79058e79b845d1e85056e0b1815b035116fe11085be8bb7218c2ed45dda426293c2ee924090b73c949988ff48537414442d429185220a6a42dd01b08b240ba3cfd05b204e1174826429185221e7c237885a8f3f0a443cf902490c7218c23184651fe9218e803846f1fd9183e0db88628917040424586bf0c1d0cf664a923d06790a6e9cf829b2056114482745dba002402c2348fee867b0cf419d85db2441131e50d84c71425183e36386cf0c1d218e0bb912518c121869988f9a90bf286c1a889fe85b3217c43082d91df521867d382d51e85217e8038f8d05ba3c7242ec6c70d9e1b4c30740e181c20b1a42dc459202d153e2a784ec90b3077407f857f225d20ae0c2912e8b3b20ac2ce484d89fa141c2848c6105151c76426871c897b199425e47df8fbe2d2a42bc4d313a10196032817490ab03249b046318dd2453c374863090a32c341888b3a8e6f1cdc188831f1629213e2a29192909b02b4053884b8a1644ba365c0910d9520de008921086270c4c41b4257a546095a057c0af0152142a424c10f0a8f151c8fb4065a0e6019241fce0d019239721a9c9591276257c1a98952907b002c4a6483992aa470c4ac482fa36e49744a2482ba1660ed201dc02f0076374a412c83526c91cd66fe82f31b891c0e77c82d31e6115562aa82e905a637422aacdeb059e377a2a9cf791e0e0b747e6433195060c7c533428d9f624cc4782417b8aaa07c205ad10b024220ac3278839016a0cc4381882500161cd400f864b0a6a44548168553051a161c39c912702f52096325869b0e6b16c432547039056002c5198331144e28bc381930313851c0e415800b14660cc45138a2f0c9e20c488588271456) (ReplayFast.packedGroup 6 0x142a02ac1b70946024c8ed864b222a047c0cf813b0242015481680c50cf6203c1b88cbd17aa05a42a092cc82d3003c03d8883046d04ee0998684818b0a4c057409381e203bc2518133071e06dc14980c5019e005c12784030c9a024c044813b1b2a45ac30c82bd032a108c32585390a6a10a209dc38f0266093c20180c5036e128c07780f1019e0224839836d0db60a4c04980170c9a05a48e5822907ca04ec42985d9091504ee1c782930276354c284850f0a0217542fc81190851093e0b481b7071e04cc25180ef01e2033c83a868d06da02d42ba82298c964454887813a82d306dc1c78133094603bc07880cf018a0234048822d04521ec427586ba819f0a4c17a860c818b128c0b5824f0d1a03140b4816b01e203bc099838f036e0a4c1cb822d019e1832062c16b0d1a05a40788133071e06dc14980c50752033c28582290d770e6405a40c590620244062468d8266177419d424f81e203bc2518133071e06dc6ca90750f621c641cb824f032a44549204685854e0d0a33bcdfd05ba379a32fc783136d193e8ea87e288eb11d422a8fea8bff06440cf811e8b5f253c83345a9801607fc86640719e06002c0388fad040216a42e28faf083221822d4cf0300e23eb41008521001616bc2d484191f5d16a62ff84071f3e15ec78180711f5a080412485a88bff3c0c0388fad0402148400585af8e363e6a2d4c41b1c8501c62d48e4307d601c46f545a98b520fac6f545a99e0607fc005841b10c1028e08a8848806f148405180368b3b148427cc207081f013c2d440a181de20da038cf03001607fc43080a11f5e032478181ff001601c4385871502aa103c7cf40a181923c0c0ff800b005a149c9a287310e2e028400490cc841b171428d800b041a13e42ce455f8f7a092439684f90abd16460058d388a7f0d8c1ad89ca8a6f1bcc8d445058e324da2246ca25089706cc96942fb837e0bec8ec817888931644214444582164a9c6a742898cbe4692130c04104e5086660e809502e100ce01992930b59068e24684890d7e1b1c25d844a827b020432340538a5e1404282841d0816014c080864707aa020403b807d0bfe444c363853f235206ec89e811e80a714dc297805301020862029c41d0a6e14d428080b500ee01f4148844508923e44205841d00a6141409e85ae80a714bc32387c10842107404086db0a0a28840d181b9071a193400b805300ae0984622815905121b048bc464d821a15fa323c21b0169110e8689261243d0d7e4f2893d0366191c24c849313d2278c21583b713c202ec22189eb06be4c9c2da89e68887474430b83cd10761bc432884e7037e43444ed838d071e277c4ee844306f60ae4653464793ce22cc226864713d224f40d992d10f5e1d744f5864d13b622044ef864f0f422a4a327c8b7127919364f5864713d224f40d987068c8f2e9c49e82b113bd087e2fd868b043d190646480b48bef17dc3768e7a8bef2a043738a828bb717e43c245d79e1a3f142e7c00b266116e683e8fc71faa11447ec44ad8d8212b22d7c43f230a0e022d6c033039516a601687e487c313b41f08c1c818b014c062455d8d7e394a2a7c37304e5152e19f92b4862f281418b44d3869e0d6455140f58c8603d2245d17d0e5218fc35d44538e6e126445743e3866603720b1c3e302c6114a183c3070f9a467a236c527230e1ef2213c0db24f9108e82c864a87c722c422943b1a04e171481443998cee086a1afc35f099e13344f541258c8e04921b0c4710d190d7e56584d313c9031e06388bb1385087e10f81be86a7133c1c4434d899e272a18bd30d140d0bc6188831f1631082e63e820b0402166215acf4520b60b747d4429b94b628dc14e8952820b33d40824269879a36949664251879a4b341c981be83df22743fb41d1871a0e4c966416f8b06153a073c6210b9d031e1af834d139101062d78041018e038e2ba8aa6818f17ec07180410102086c1e9852f018e442c20c82930b52102c20e854b10de0a42071c0c7074a0102063c8a70081026e7e682dd1ef1018626f84e309ca2d3a020c5af00c20fac03080e30ad2039c297804104d2099414985a908161a14320816f0242442c418864f0136074431f910f03de0dfc14081b701e2031a0e8c5f9050a03320b7cba701c70184297804104ca146403788ad2212038c06640e787ce01862d7804100c2099407384a3174e192c8168bd517e617548b591371121056e78a82011fc9039e073806107aa0fa41ef804100fa01dc1348265052616a42d6840b083a17dc0ad80150199056e1328269052617dc37b837f071e0d841bf91850bf60ec466b829081cf01841f483df008201f403b826904ca0d14149837306ce06ec86e86dd0d7a039c205841d0bee14fc08f80e902b62e2437c415b8c92223c3d688650f3a0e22073c1bb21ba1b0414981f7081610742fb811f010617ac06d85fb0521020e8c8884d24dd01862d780e70082099404184a3106240b414284a30242192c88a910b08320fbc9538d950e720d0c1bf81b702462f5403040eb8732215c5424083808234d407380830c9e20c4885826904ca08f414985a90b5a106420e85fb056a3d64413848b0d0a0dfc44c855c810701041348265047a0a4c68d83db0b5216b420e935b03a20334523833104ea213c04188590731039e0dd8ba7187634d40718d1b04a2)) (q (ReplayFast.packedGroup 6 0x10e67098f490b3a40da201c293072e08942014415852603c408681f280f70a4c03d807503e5100e28581368187030c4a2435786b20d5c1af43e38d2e0df21d0c3cd050a4b321cec599073a0ea416d8070873b0b741d042bd8f923b9a0d7c16d073a154488d85b7057a1912084c35f035e06b44b3403380660422067c033019d0f8601986ca843f00cc10f42fb80660bea1ebc0330a090f3e01983e0878b00cc43a42038066080a1cfc03307c50a8601982a0873300cc1cc40dd806603720b7c03302dd0e7601985be872700cc274439180660f120aec03302b90e3e019851481ab00cc06a411d80660472121c033048504460198110869700cc1a5437d8066208208cc03302310dee0198718800b00cc002433f8066159a06fc03301bd0bd6019851084fb00cc21c425d80661e2a11dc033080507e601983d683e300cc17a41c5806607e20dfc03303e106a601981be826f00cc0d44131806609ec2b3405b8bf600961bd823b008604c4131808d004a2a9c01981c50b1618fc29885710ad6144407980d7026e189413e8402804b00cc1bd823b00862e2402d85310b1645ac046813104c6498c0e28bd501e643bc34481e501ae04dc13e8025080607ac19f405b811a04c411d804300b60df41bd826324c607141c8838f17aa32f412b86c70d7a1b2495a825d21a6200a1c8c23b06f643ba1c7c043011a071401380d7197a152a1bec1f71a6a015c0ef867122d5016e1bd823b0262098c1118d2522d60df40fb8d3500b6015c089839c86fb498c250833f883e097607588cc847717ec11d81c5011a00f428585fb06fa0cfc3218729023e174c0c6825c867f04c4131837d197a2f542fd916b038a023401e850b0946368408f9115205a44dc0c68191067e21a21bec5fb0262098c9318da106fa088c066437d811a00f40e28077004e03942fd84a31b4217541bd813104c6498c066822717aa0df21c6c4dd082a05921bec4ed025a14e409d847506c2107c800437b816604c604685fb197a307402a91f9245204c2165c04f05950d7616782e71d290cee16782e385ce3a3a09cc01d23b217f409c8404859b0ba41d4427789460d72123c2771ad2091a147c03f171109de5d3829304ee01543a3838284ef0a4c3a3837c848f46a496a92cc8477128c09041e1801e078210bc22304d907ce01981b71019078600e888683a300cc090807b01a9056e8ab8b9102b5073e00585c90c59029e00882bb0a19009609680a7004906963a785e90ead06860db83ce832710bc50e417b806614bc31f863b0ad6160c351839e82ab183c5c4413b82763aac20d817b1d6a04ec7558e1702aa0f946e341559ce207fc09d8eab0d0a04ec75581551d6e39c404b84071d5905ee0aa8eb70b8a15640bd828f1ce2055475b81a11d5a15ec0c982491c2d068609d84071d55064e09d841b1d5505ee09d83df1d5504de00f84ed0476199c09b415588323aac09dce9b102239c208dc2e1059a0b8c73640ad84462252053c22306760664327403380660f741c9838d014e0332052c60b10f500ce0198081015900ce01980a50ab2073410b80ac81a3010413740c3869e2652019c03303a204ec13040338db600cc1f383eb18b500ce36d838d0726033401981e1014a073410983ed08c60692019c0d10276091c0198bb517520b745f0403381a2091c01980c318ae368c16e8cc281870e3c1c68c0c8067078401a80d103e6002c09d838f07260e34092803302d60dec1bf826f0cde4aac0618c63216a311a061c38d071e05ac1bf866f0016091c05280c30e621cbc38b90b1023605546c780c9173236c408b84690349046e65b82dd1ae900ce366838f0dae1b143698393071a1fb43508c5702820df4019826f25563592068c00b02760784052838f0dae0e4c0bd852b0236315c061872b0e621cec38b80d11b3a09dc8fa8c9881a306841c7819307260e34068869b19320dfc0a081ce8237078405281cd07220e342318457034a190c9408ce30236291a36dc1e1001631740f993308a5704ec5dc4485890a14aa35dc9c9139e27346b189d080d7013c03592a48d1b125c999406b855601aa342c4171d650bde8f882f6893b04ec24e40978a4e025a0bdcbe702f50e7609d839c8cf7079428481c309fa1dcc0ef461f836a22aa2ecc1e9115916a61c987d68a8f0a4c40b453f83d221f2281c13b0a8d05ee0bd910689d749c43ff44cb9c4a4cc4723448b8de2039c35190aa88db007c0db88b886ef011c84842658ae60dda12bc53f14da0d644eb40d18b0e0994068825688bb0bcc817434184e60d0413743a987523b1473f800b266239fc0ff820125850ea61ee845d0751025e04287bd012e15ec12f8033099611b222ec45d0836387222eced908ba106476d445d8b8a146c06480290016187c2038ec688b3013c2d443a987be373218cc2cf00e10a2610a82210631068e0cf830b0391028e09d80a28213009c00285030212068a127c24f116a3f82127c24f1faa11747e3424fa0de11647e142378a4a0b2a114c5bb05110836017820c832b02cc07941699412228c4a2413b883607840f9809d0b9e2dea062c4a3148d02b61c9838d0199029e8d680a4812736842518121052606dc08f807d0a162e9c8d480cd0082029c997405580aa024c25183eb024101560db80930946047c02a81b705260db47438f5b015a) (ReplayFast.packedGroup 6 0x107c6954149a53210f469841458052050e20d8bfc80e71144014845700e6027e20f8d8a80e7115c22f807301a61e1c3b6806080e701cc2a586fb0ec2352c014841f000e366466285310c8648c2039c09f0052045c039409f8052107c5c94073883e304a030c3e907ce023201cc46b08c6304a014c4e109be13945a8802909aa018435b84e5030e060435884df029e119a014c02900c200e427284df141e027c4d74029807200a40a2806100e60ecc27284df141e2ad40b78bf702860524609416f8d6e13940c381810d62137c1ba814f874e2d520a2c4e509be2d4c0de89ae80c3137c27284e116a201cc0a7840908160184014800702de0d54609845708c630246078441090a30040a283e7182d0d5626f84e509c22d440308029000e11c4235845f1af6362c22084851a9a0f9c0a28d9882df01cc0148c1b08e2367a0a7c4e109be13945a8813500520ecc00384d909ae12dc749842880e705bc003814f0ba63ff49be835501d200a41d984e509be241c5aa820507f2461421484bb164e165429a880b244e19a41c58a0f20f201ca1c5c1810d620e2a1fcc4df09ca4df435b818703021ac426b83a7141d081626f84e5000e174c2f186b7030e060435881352442283c1028b2682df001c0a785d31ffa4df41aa80290766198421f84d5032e10a429a880b0d22169400f885d09da05bc24f9370829f0d549be80290766001c0a78c41096a10a42e88bb0829f4df41aa91a109ae119c9be84d5097e03a400385e30d6e13940c381810d62137c1fc814f0e421fbc33f8b5487f34df426b84d509be217a1dfc78901a50d561aa84df09ca13845a8840908161004483806100721adc0c381810d620f1c5a989af030a283c04f83a7156a2d5433090ff03790d5626f84e509c22d441ff8401120e018401483b3000e127c88980db0966483442e853107de044c0f8420586aa477a0dec2b11665055669285d5171205541b880550bf5051601c8029006a14a2014c2050052051427284e109be1a3c5a8414597fa139426f80ed141d00a61028029028a12fc64b800707960f6c03085390db1051610284170052050401c8c1318b200c420c84071b3e359c12f937921364a52014c03909ca10642038417077e00a41fc8467028a367c0de8d6688cf139426f8a0e87f30efc2038c0326f21de43b6854b079630021dfc3bf07be2dc21dfc41707be2e4c23383db171d081601c8205077e002c1e583d51706159c3e48c3c877f0f2c395876b26f234742b384e509be102c5a985c51a6d081600384e509c2137c1028d1707b6101c20b8b5100c2461467a8d25164e2c2415c8cb2840b0efc102843d0eea1ccc1fc856b1a6d10f62a5843c87f30efc1fc843d87d62e0a1fcc3bf0ae108161df8d3125321dbc3bd93791a3a08142058d36840b34c494c87750e66146c61e825f0b5a081466c43bf89ca137c20c840707ba0f7c5a9808d0ede1dec9bc8d6b0b8a35c2046d2990a962e5a01cc039178210645ee840707960f745e48bc517ae14749bd4039811a00e42318bd2807302341df87970ed600e42288bca807300e45d280070ba612c45e4937b083a2f721dfc00700722e9404684e309be126c228862717964e1c61140d38b9a034c21e408d979e00e45d2808d022e2db2046cbcf07ce2f5c6a587610df6152c1e88bc4807302341fc803917a614545e283bf08e22f021dfc4e507be2db420c8407077e2f745e4876f0ef64dea28ac3d1011b00e45e98467179d00e601c8417178100e601c846b179e02341fcc3e717ad023628f841d08122f7428a8bc8800f0fe420d8007011a30f41748cd888df4dec68e408d8a56001c2378c5905d233ba043c08f011a021a295c41f07f30fe45d583f9000e0ba45dd451da6fe1de21fec75919590f0e27284e307850fe629583fd07f20f6c1f383d107d234dc68b8d3100a22e0a1fcc3fd0a56001c1fc8d911a6e0f2c1ee83df1aaa369c5cd92990a3a18a437d87bb0ac6081c63243f987fa139427185510ace160c1ee83df1aa22e5c02783bd0ede1dec1fc84071ad5160e2b384e509c6345c69883eb1706013c1de87750e6615c69a28c3c8acf0f2c1e98d308aa30ff400385510ace0f2c1ea8b8308ca34ac20480291a3a13940de4567800e0ff42a885671a2e001c23284171a99159e2a8862909c6137c94c93810ee1154669383cb07be35240288b8e87fb0ff42b345298aa243e21fec571000e14a41fe852b0b0635c423784091b3d160e29483fd006a43e43b086fb2532350c204846f1a99159e2b880350a56159c1f383e91aa2369c5cb90f9218a152a2b3c0070a520ff42b34571800e14a41fe83d1000e159e2348567081235822b5c76f0ef6102c9bc8d1c810f32440438d1c8acf11a49c14551a18a4a62003c0071b6614ae27284df0016010455a41bd80162152003cc6b000e06f469e852b1ab244a42a5452b8a562f8c0de8d3d000e016410383d31b59152e27284e326e914be00587b2837b06f420d8be2837b001c20381bd1aed001e5d0800707d636b2003c00707be34f2003cb9f000e14ae295841b1a7914ae295840d1aed14ae27284e10af60fd43b58761170114561da877726f514462e2881c8a0b01f403b8185100913a672583dd07a612862658475019212847838f09248e3c4a250d3311f963efc22cc52708b111d66f793311ba5)))) (q (q (q (ReplayFast.packedGroup 6 0x106c41b837504c608f4162810300321a749cc90f11a4a0274349868b068a071c046804d00360c3408586cf0c42164c00281f70065023601485d5059220dc20d840d00960dd411e82c50d3a4e648788d25013a1a4c3458345038e08a4073848b0aee4cf40198d3507d20cdc3b140339cea26ac019933105ce0c7c35d83311d7e1314532407b8fd20c32019c5f713561aec07687ad0296458c019404d8442078a025cd25114e0e92022c01d080a163427f8138804709d401185b68053012c02682930052011434c86910d0e1a6c29a907920e6023436781b700f60bec091408d805201143438691246e0f340d4404d81a600a402285350d361a1c3488699246e0a4c02685f3048e05ec046828901de03c42a3404d8052011406985350d2201348f583c4809b00a4022869b0d32034c8e592370526037c02681d5011a02bc2bf40df836e00a4022869b0d3202048a081570731013635591ab033e15fc02640d38052011429a8691246e0a4c47490fb0b0e48cc2ea847f079e075c10a4003800616f204fc00323e50246001818a810f000c3da40758d261a2c0d4404580ea01140b3808701021eda043c075010e011691b84db00ea06dc14984ad239202440ab8045045e1ec411d8285073101160ab80f101de06dc0448397030a07c40224095822e086a048c4db011b013489f807b228101d603a84db013d01d607884db0052055491981b7246e01d4349868b02b2024412c8095011a4c24187810d0c49025610a821b210608ea048c07500521a2c34980910d9e0234553409180ea0564014868b0d2603c426d8155036e48dc14990fd233e06a404081e904360e6429885bb00ca024203ac0f109b600a40aa81b703d248dc14990fd239211b4005919f002e01d4306821b0c86024692b84e8811b06fc1c94029a69600a2045c3dd07be086a030c6710a19011608383988053022c91b808d09b6012c149806117be00a404882828053012c26d808d00c21aa489184d9012a01140408028808b012c26d808d00c21aa48918095013e06dc10c823108e60a4c0228081109502560b3815901de03c41cb823b08520f7410d408d836e136c149813323960dc4116808d02e6361c0c2406180c20f3404a409f836e05c464b819900f6451a04ac04b052612ac048c28503aa067c0608081105501860db84db0b0e448c87d8061248a025426c817104ba090c06f84190521023e0059256811b198c5d7408ba1fa4b32043c293015e0572039c0f103e501860488c4480bb0dec0f2404ba46e43f48d440399fc23c3c16e8f8080672cdc5908b3d04721a92014c1b7225e1edc08080de800f002c33c40058a620bd42764003800600a4002804b0006001401480730006001466e8c43000e0b9c6004007800600140038cdd01b6000c0028c4300520b848648d00800f000c00280391885001600280290066001c1e88c53013e00e622b881119c9001e002800707a2314a003c005000e0f446754007800a00a40038039090a0b9c16782e1181e32fc8658d068073036c07282e7059e2fba019c3d1000a00a420d8d26800b001423580030052012c0a28005000e0f542b38b8308aa348401985351a6e30f40a7803919220bb416d83fd19f900ce0a2803302dd00e612587c88067001c00284551a42174c27184df0efa1e6424d86270bf900160148039028600e4014800502be00cc00e9065005100ce014815f031a010c14981810066009c06d808b08220182019c05d07960174003808b0ba60f1c7fe4005807201740148293010e00cc0ab8005030900ce01c82930052010c24880870a1601740038503047a06041e58c3d011610340b784210ba63ff461180db1a3a1dac69b80330f8a149c1028eea811700a40218d2102de1df438080d3171232b2043c029000e0224047808b0f62097439c8ccf011a10940438d21077e32b2046c4e509c2138c25b8b4c80c312dc9be405d800600a4025c41b1a2d00e602580390052036c02e806102be419202ec0290526036c02180030112009c02e846300e7107c6a64061805201840cb849c80c3001c2e9825d1ff900e6014841f0071012e014845108c6107c6bd40038292012c001808c809705240308073076e001c27284e3037a061c6bf8c170ba63ff467a800307860ef41dd8c83009614f404081e4830f4a64001c18700c200a420f840d000506f60c38061005206f4238809e837b11ac0c3c149028a34c40c39298829305140de816f0ef21db40a441bd8052103420f8061037a000e00183551ac1000e3b7877b09ca138400184f707e90d562318d66837b00a420684e509c2138c2a583bd0776002400084f5076a1d843b583f707d62e2a0a7c72b0ed605ba030c07300c200a40a7840d1ab9053e0398061028a3484014814f0842360a0a7c4e509c614949bd80030ed60ef43b092be80c30514030814f1706152c0c3c76f0ef605be0148421081a11bc69b414f80c205140148421081a34dc68e937b0ef21db494c83ed1a610186030851f029e4a62030c0610df61d845c08c5f17d6001a0a7c0290df6000c3b08b81081a31220a2c41b005101ce014841b00e600a40b7814508b6053a0c0c41f005105be0b780731a4e10cc1db8029083e060406987870eda152c1f48b828303001c27084e309be32b439c8d25183e49845ab416f80e600a4227841b029f) (ReplayFast.packedGroup 6 0x52e0f4804109d105260059318828b04e498780c91c7e0b7471241398cee374a086c273010d00c61748318805700c40158dbc8217020488540d18082031e0408086816f02cc137409f882a0682044c089016e3714737808b013d02260448ea7018301040434089816e371473780c11c2a097c29380c701123a72063c3dd07963a9427c8e9e816f39bc05b83df07aa0fac7538e9d1d3e144475240c188363a7400580899cde4cc40448201259502de05b84191d3902de020808703d2002c9988e6e813f002c4498e9c810f46a45d3800b1dfe04345178499021a46a40058087144a027c086800b145e030477f85e9016e46a4931810b068a4e441af40b7801604340438a25018228bc77f91a9016e13c451a92e502160d7a05bc6b90d6a1acc005810d010e2894060894d145e4d8c3d387db0f463bfc8d485910006027e2788a34810f0304005810d129a28bc9b187a521ca021c32b8a35005203dc1af4087813e0e1c060800b021a253451793630f463bfc37380870b6a28a204fc0c70182002c086894d145e4d8c3d1874d14420f3435980b7013e04a41af80290d2a28d2063c325021a002c063835101a1027e086800b01823bfc3058a230d66180c4a68a2f26c61e8c0d98139005228d41a8809e82730c943d181b3018e027a086c00b01820abc77f8a21075e46a41e681bb027225d40a2835f0292258c91580ff021a15fc9a941498376002c217896506d20e6a0a2c00b01820abc77f832112de156c2cd4139801603041578eff064225bc2ad80290b360d7a068c029146903060058a3123522e9c00580c1159a211c190836906be0dac56791af158d03060058aa501820d7c0148acf23522e9c566842f153e17a41908293079a28844b8922b01a20434987917d1a690436326813881a346a40dc839b02ce044469a83e7016903068d48ba700163bfc56380d109320302068d1a9174e0c8477f40c1a35206ec0058ba71dfe2b1c86e853723fa2b3a044c1ff041239ba041c08301861cd2041cdd3193e370a039c1bb07b20bfa02bc18d0f7d0056088805703760a4c01f801500e605140cc808304f20e5c86e839b1712036c35e86f306860e041c680d08107015c00a8073021a077c147830680e705ac931401580ae00fc08b810d03760a4c0608073002a141432d808301120da40ba40c1821a015c14780c1060e077a060c28f00ae00fc08b81bb052609d4060867501aa121c0cc827904fe1be45d390dd0736163c89b86bd0de6141c29e8bd5068612e41c081ed080a08f4020814920aa411c81f8f6d20a6172c29181c0829304ac400820105690306147810d00ae06ec1f080c10df219ea0a2c03f098d050e25c907b17aa199209cc1e9022306ec86e86f3174e17ec0a481bb21ba1b045d39263027204441b3814306660a140cf813387d2047a088c13902660514088413383764374360806d02920b1416185090a1e007409981e50af105260dd90dd0de603fc08f8d1b0272052c0884139837643743799263174e28845b483670292052c09c4149944204ce9318b6906ce0522088c1bb21ba1bcc5d3814f26b60444038c3a900e20b441ce4111837643743798ba724c64d6c1d4811106ce0da485b4111837643743798293174e04cc1618111003a14120a5c1bb21ba1afc8cf91930de62e9c0a5814f829e06ec86e86bf233e1b0415d827100fa21b20a7c1bb01fe04cc08f414ba32213f40d2874f0642056a0a4c1bb21ba1bcc5d385fb0222051416280dd00ee08cc28481e503ed04469ad8111111d05161f5820a826706ec86e86f3174e12441f491470f6e4d4c06e8145026607ac1eb8d34828b17ec5b48143873a002c189413981fe06ec08f8491026722342fd935b022303b41d4410b821606ec86e86f324c60d145d38b6906d2002c5178a35091a28ca085c1bb21ba1bcc5d3926312ba25644af810b12a61c7c49d8b691079042e1b38369129a36a449d410395160c5452840e7895e02fa06fc37f264a0e0a069c1f90fb1030e17382cc815f42743ac90a6811b398c0468e2d1bb23ca47a08f330192491a046d3311c1a408c41f8459202101ee451933a80eb0d14026804b263a0abc15680c2809b46a410b80cc8097012c4e5834f14a5012e1ac834680670c0c1094005800a0f342ea804b23ba0014019864700ea00a40028033051e0204026928906d646a2026c305023e06ec8d4404b800a00cc349868b0096139c39c928906d60e948d4404b8d16001402586cf04ed012e1e681be803717f430c80190845001634d801b06de1a749cc869b000a11241374045a0424cc479e40338d3600cc0088c19000a006c02285d50e261a4c34580ff00920644308807b06060932024c24302220122022c69b0baa0b1c0088033803600142ea869d085200cc27f8045058e110c00e8404808b006c002869d085201141b7833306d60aec025807506061c9c966404b8d3a001400d8429008a0dbc1e640458d3a1a4c2ea82c927320112019c69d000a006c21485d50d261a2c0e38033058e110c00e858905f500ce2ea80328037175400d82c50a7200ce0e387470bf9006e19985390d16071c00d807502f2101c2c9401b8baa14e436785fd07ba09da00cc57523b90016014800506de20dc2ea82c706d61a4c34580190606094200cc36f06d60ccc4544005809600a42ea82c9081a)) (q (ReplayFast.packedGroup 6 0x1bdc2fd80bf0bda2bb4833912d03de1ee40b582d880ff0a4c03f857e829f100c135414ba0be15840284027804e075433e40658de20192087c501021d052600682e4826f00b429740a7803a029a095c5a7045104761ef836110e5026e018809a82330b4c1758e6c821f143c2ea828a81970eac01880cb1c69035e54180d7249228cc45f89aa81af035c4ea81b1099e2974543895d091e4602084c10f2215035e06b808681bf02cc2a740d793561d2c5438029151646cc52e865706a22574545935b241d02a6028846b0111028605980a9100a06dc0ab80a1019d007e00f86d10b624b3404380131f22230406c839704d1007e04392cd01ae074c00f40d7879a004c33e80d91179007e2d285ab001600a4084835f259a021c1e6801301d2007c0798b8901ae22f473c81cd03ae134c08c925702e9034e17891b4818b07d404640498aea0e3a010c95314a60ac452d401382f2010400981790086008401f80470022142431087d906120c2c2a68557032e067c02483ee802705e4021826f04e60314010803f008e00440698d35029230643ec85df066614ec287861d01be08fc2fb8043001e05e40a58c3b16d209cc1a2826f002603a44278fa3037644d409580eb111a09e409b8253024e0e24542865d074d037e0078043008e00fc0bc8021018a00440a487d90a1e052c30e80d304de09cc60c853b0bbe34d40058013029e03c4427913501be12bc08e89ab0bde093c12d917106620c7c1a68438829f010c0bc801104de09cc60c81fa829300848b5803f01a634d40a48021214e05e4021826f018a00340a7915903c603c4111812b0bee0cc44d5861f09e60c7c3d28a531396058687280f6829f00fc0698d35029200848538179008609cc1a280c50256061a0a4c6f90041034e0bc8043018a0084008800f001a05240a5814f01a61be401080ff001a003c021803f02f2008406280110292052c1f3814f01a609bc13980af0ab20c2c21d86030c3a15dc3ca81ab1ffa05842748331135612642f7863082c300fc0b082090aa90586023882481a700340628179008609bc452822304e600840088c610602034c03786f10dea1fac0ac81610b51053e1f38179008609bc11180c50042004c00891591a22318428082a30bb61f720a5c84501990526137850f044e1f640f186e116b103160108179007e011c02180130022003c0f482130436074c2ba8573017e0104062850f0fb20f9c1e990a7011a1c2443c40c584e609bc19c884502da0d0437b40218042003401f80c50436084c2a681e704ea07a40bc8043002201040a5826f04460b0c0a48991072a30ec2fd82b30e7e204c2aa414982f2031401f821b0ae60034109854d03ce010c020826f0022088c16182270296008402380130292205439b814f09221264249885101ea4a04435414f843607a40c0414982f2031401f821b001a084c2a681e70086010413782230296008400882c3007e010c2fd80f580621554064887101970b4c7114021818a00fc01040c5801a010c01f80c5030600440bc827306ce0b0c137821d068a30ec0a48b6901d203ac5d385f70bf61d4c065888f112e04a40a283151489032e3248389111d0316066800d007e052406281790086060c1378273008e088c11380cb029e291c0c5864b26d203d20a4c3c91a69032e0bc8043030609bc1138223018a09cc005803f008e421c0f580f50316032c0a48475099626ac06488228293004c0a4418b8026291c0a4c0f106fe1bc434580658bea019207ac01102f2010c0c1826f04460b0c062803f01ea291c2fc8831050d03d60238183024a010c01f81eb001604e40a285532662494c76e40c587a203140bc8043030609bc01f8047002200340c5936903d6033411182c301ea049409c814512a6254415c8ef502923dea0c5c4a3007e291c69a849102f2010c0c18273068a061e41c8043001600fc02384750192132a0c1c04102f3061401f80870426086c0c1800b259a05e40e985751562126492b80508307060c0c2c8a7010d060e5d3808722021bcc2fd800b15a203c49318381007e084c10d81bb079a1c248718831024610dc14280191e860ccc018418187ce0f4c04640fb89fa142430a8422807303ec01c417b8eb61eac1d6417980161e420bacab10f22133c24c933322c6436c3d3818315321d2492641738cae0ae41a8832c82e3149c2af416f8aca1f1a0afc13b0dd60b9c1688ef6807b048400f880f007a20120aecc3b0bf5056e07f90f4821f01dc03e87d081f700c4400405180a237d41ef80cb8196021c0f485d681973c340658fc5047a01446fa933107d61d8a065c05107be37d2028c0511fb60f7403381ce80a3032c7ee8051079608347e2405181963f742ac80671f9e0fbc02890a48197165407d855900ce191c2ac8067019608f431640fb88323f7202fc2fd02a900660ad9177032e063c10880ff073204040cf857500be00641ce8f9100160f340878285147e2efc0a2897312de125c4b5401980be45dc0c78211033e15d40f480190bf603ec27483cd069503ee014815c80bf45dc0c7821101f6017c0cf81c3029621dc0aec2a102a9056e8bb821102b603fc07d82c70a020b0c0cf818f032e0e640f480291b021a0c2748155045e059c2ee415ba2ee084407f819f031e0a9c86881550406043c412415587ce04820a7ce4b0941) (ReplayFast.packedGroup 6 0x21620d811b1fe1001e0a1820f08423c8420c8ff10a5a381c72b800b0b5a1cc438b840b1ff2021400341439e420f7c4088ff0825709040a7411b9e4220447dc408b80324be2023c15f0236022417682d71de900e602381ab036e00e45c4916b022604540dd8191031a105c1ee80fb205a101c29c829321de022c05a81e51bb6050c1f1812b0199050e29c829302c2050c0238b8903da095c466817906fd00e60d58113022a06dc0c684170526192c42986410a6615a40208513008e058425c81ed171200e20d5c4a303560f7c09041ab8356011c049827c8357128c1ef8830812304a404841a9837e15da096c37f025a04ea034c545035d00260348009000d069610d80d6834317140394199808e04620cbc0130ce1063e8af921b2301062e2ec84e882cb1374204816482eb05d456c822b02ea2c8a0c1c4811e2505f617382cf1d2d03161118244811b0a4c1f583e70242023402180c507ba00640fa823d008202ac420817d083e0114206883122160f4c0288531031603340c7861b044e1e0466784b70446016c2568317050e0cfc0c1418f8a62146431d8569030e03aa0c5c0c507ce0fac04683dd07a614c42ac85750ada0484109823d03ea010c2068293221601442f1841f015601143fa817d0a16210461181ab0912063c833932303162bb20c7c01903a6264439b80d305622812062c3e707d604840468019106202d48fb91f904260f341d08ca90e1102361ee83eb07a60f9c06281e9019e0232062c0b5008203120c5c6090c61061e2f98023038903ce00980f28307060c0c38a19098228520c3c3230d75060e8a584c9099e0c8c53d4035831608f41ee8def030636ec01a8187083a10246fd8df10a4a02142bd8dbf1a760e8c3b081410cde1dac1fd84a509b9061e0c58187008237ea0c3c3dd030616540c3418b831e37ec1ee818a830f061c214418f819e021a0c5cdd3030636ec12f808703d211d20c1cdef083e060a0c3c4071bde10240c1cdf708c60f9c028418189ce163a0b4c66b2229058600c837682b70dbc3f1409f810203ba03bc07700fa027a093c0190b4504260848041074a021a084c1bb21ba113402086d1269a1af435f839b052600641c08109024e0d0c0298d32824f293c0ad80d9061a435c3d8808100fa1522077c019024100f600c81b71eb600f2067c5750082334c34883cd072502ee00c938880e701cc4e98181019e0d140778a7d00e6274c540895b0caa02ea067ca8101de29f44ad80cf14d2049c544865502c2035c1ad871082c301cc04989d2824f01cc0c140cf819e46e454440cf80e6274c54080ef14fa13044ad81b31ad2035c3f987a50f9e2da406780f081df01cc4e98135024e135c077412780e6274c5408019036e00a454484cd12b606cc1a2812714d2021c0668cb114b6195c2f8848324121fc4248875d23b61b545264127868a01cc4e98a8112b60da452d865701771c4404980d680e7256c0d680bb01ae01cc52d8a81099e1fcc0b087a480e702ec06b85ef01da01cc53a849512b606b454085f7099e1fcc94187a70f4a29a43c787cf08f213c42198435151229f40b486ae817702ec0398a751502124c4ad812715121b8c1b183f30be2062c53e9391086605a68d086b507e248745374127817601cc53a8a810926133c4ad81ad065e29a47ab800b06b21e9451890e5019a44140938c68817701cc53a8a810926133c52d80ed02d22e9c534407392b606b454084cf030e2a2405d807301ae1fcc94187a514d2439437981bb23f60e1452d407392b606b454084cf030e2a2405d91d100e603b42678a69001605a45188a5b019a0dbc19e40bb9502256c149849901ae01cc32886f10c2e10ac5378a6903520edc05d86ef0b66328a0c3ca810dc6133c080895b035a0d8c0c380d708560edc53780bb194635b435a87a50f9e120a0c5c6a70f1a1d020c3c5f101da0d8c267895b035a1ab43f992d709320c543d387a50ca63a44526874521ca188c17b824902a5060e01489d2830300a4544417986ce466c0664169a2d2439c7ab400d801a005c0ee863880f705a403d92ea82eb41c456e8299133505b6009811882d747b433691ea82cf18948f540938032024a0acc87f05820a745354157801603c20a5cf4f1fce030c0fe8081022e052c1f288112061052e0a5814f8c96035a08cc0d9003203ca078cac7025e2b3408c814f155e03c40438081037644044b893130de606cc55e8acf0c12179c6e585590435053e1ca92cc82332b340a7831f0231053e078897103661fcc3d387db0932021c55787a1153e44043798365159d046608c80f1899e1334078835e825f038c0434119a2ca0d5c1ad80f180522b3a038c39d00e20ba408c40ef803248fa06fc0190e39033e32a86e4817f00743fd4099892e04bc6e0868c80330264020809901be006404c8041014309b40b3826e8033026407780f1036e0064201815702b2098200cc0190199026600c8086811f485c8c940198102006410d407f8fbe0c4418f8b1c803302041f390750aea03bc07881b7052600a42fd801924c64374871910b019e05ac1b486c105860e6443682310132099444f855c803315d4014808107ce41d407780bf07a603c41ee8575005217ec04083e720ea03bc0db829300fe442c067931301424c1400c816d02d6053c047416d8522111c200889e817f))) (q (q (ReplayFast.packedGroup 6 0x37bc026841f1bed013623884630112013402840359b7616546e9806d1bde0034023808704de088c01a8d3500b100d66e980351bfa0bcc044806f18c200aa036c10d1bdd01a6453812080cb038c006406380c6086c006406381020032030cda100190176374809880b71e0c0eb4057893e073a029c4a3013d013e331815a8023004405f4017802e0522026c0190145011600689aa8057155409c401f803e021c063821a803f021c00f83e700561c24982402b808a0134043801f24c60f9c22683cd033e0a1c108802b024101361f3801f0376498c1e68087008a067c07e8285045a150400981c0808b0f9c00f808703763212015c0190701007e01583e7003d00ae06383e71061007e04383a1259a0f341438211024208bc134800b025e00742b992570315007600e804103090076020801f0832007200fc0870212007c1d2401d80820344029801d010e0e9408588310032086c2b6802b05221a7c20981b909b900ae08483cd259a0954341401d8082021c067813c801f08d40cb4007808e0034043801d0446001c04e826704c601cc433800f22fa021420f85c501d64022007c087003a001c13180470446003c011c1a70c7a004c0a48670800f021c020801d010e011c111800d000e43c48be806f07ce31841ee82a4800f021c023801d0446087443382b7001a035c0398023000e0f540158a85008a124424b810514f100ae0438047003a088c007804d004200ac088404d801a035c00e821d010e011c11185e90bee219c15b865706561d343f380eb0cfd008e0438047044608744ac893b12be076c4a94007803a021c0238223004601cc433800f000e00ac74c87b703760e7a022c9d706522a12015c047002619c406c921302f207740474007800e00ac2e280c91cb100760068087001601cc020826f0836107c075804f003a45f41f383eb008a383c2348e12803b002c1d8933103a1003e0438041008e021c00b81e1003a003c2f580ab095d011e023819a8093127c0d74047808e021c066837306ea0d9c44d8049009a24fc14b8946809b00343a585e900ae0a5c4cd842f131e266c22289b7009a26c202bc5e912f210bc4bb844512fe25f4026c4970d850126006874b0dbe0abc14a853f035a13bc56e4047810e0124066807306e6011a024c087019a0dd41b3889b05361c7c2c2400d801a2e9c0664047938a0a7449d4025839a01ca011c349010e0dfc012400d801a128c88a902d174e008c04380410126011c0cf85ff10620a3c07d843b0392196414180650091011e049800d094644548168ba70046021c143919b050a08941138065009a00e403e806d09d6035435f811300ae0dfc944804680af008c03283490a1a0dfc09690f102ca047201cc12100720fba026c3d522e2421c03181210c2e05fa012c20f026d008e0fd800d974e008c45086f1004a128c043800d0cb215bc0ce40258046228400680870cb215a40be40238126021c006866f004614c41f3804d0bfe004c06080ad0fd60dfc012826c809b008c3378093001a021c14080410093016c3f540238cde024c00680871b2a128c2fc828304460dfc31e400d974e021c020804d026209bc02480b30a62153431d818702620f9c006837f02d206a40118057221d012602681310a62153431d81870c7e0f9c00680870082004c050837f21de05a40df9369009216ec034404d810e0104026826f00ba004c05080ab21de15340309369032e068a02ec0870082013413780b101560172058c04d0de2128c0c0405d810e1534020800d009a02dc038826f06fe0cd402e8191050a128c2fc405d80e201740588580816f02dc043404d810e089c0c1800d010e098c13d82270a9a010428081ab01261faa006c08700822e9c026823504da04c440481a71f2218f43098013001a19c20d1c6190345060642985f903020a0a0ebd2c112b1073649d82b11395050e014893e826f010403980070b8a00ac13981431e4604dc398876708362064791406185020a1433d86cf00c1013e03981cd0836013c0e8cf470b8a3d12027c3d31e8e3cac79a804f046d073620d800b26620ec481483d30a4e103c809417f802617ac00e806081ef03dc3f08993039a27044dd849902fd073e0dd808121c103de4c981cd068a1d7407b89ad0ebe26ea07bc7231376073c1b98367129603dc4cf41cf801625d20e6c3151381071e32f8783266d07164ca8b2318962c7a0c9c9fb143e064c50041878526061a0b2c29302c905a6149816883870a4c420410f8526043a05fc293017d009e149802682d70a4c0b5419d85260672034c29300d1037e14980de83830a4c0e841bf85261f42032c29300c906f6149886a83730a4c25e41af85260e4206ac29301a906ae149837c83070a4c392417d85261a8a0bcc2930a15051e78a82071fc902461c380908277145c0be81828177036c05d402b82f237fc01584191c1100ae0d580070b8a002c28d81791bfe06bc6de8417080e3814700857b217a1f143e5876b0e2e1bfc70181610276051c0159294835f06bc20d8dfe835f37540d580070402002c2108e0907721cbc858840d268638020d5c3dd1bfe05e60bc8dd4831b0b9c09d4179902237b20afcfe705ba3e120a7c31d063e035a0a1c5210a363c8a08dc73d2375001e0038fb8821b07a402c4085810a395a003c0070286086a003c007021a) (ReplayFast.packedGroup 6 0x14401c809d0cde014c001805513da03b49744051813e00a4001801d007235a413980ac8053027c00e8039014e25ec5738aeb00ca02cc24c85ef26c61e9c3d287db21ca02945698051015202740478029021e27b48ee84cf01da054c170929f000e4a82054c03904c202b2053cd690143027c05880a6813f028401c8ae5016e027a053caf5016602f201cc0a70072019415880a8814f0e54576403995e600e44f9930300ca2be201cc03900522bea01cc66f019a00e456b8619008e19bc5798053014e02fc0798da08073011c17c8081007219bc066c0bd15e502fe02a805315e500e62ba84a300724a7410a405380a6027c5758afb05622612029c0c500a602fc38f89f2817f027c06280bf05621c7c4f640bf818a1c7c49f4053817a014c023409f974e0314005809f017a033454840bd817a02fa066c0c50016440436e8b69013e2bdc4bf89f1035a13ba04fd0fd237230ec1af8345152203c409486ed013d031656e80c515be25e456d80b105622b62062cba702e902fe0018afc816702a457c844d016501460d982b100a2480498a40bd816202a40018aeb05622bea058c003089a02c45b489f7016e2b849318345258d02c6226800300162a5a054c00313062614054897b2606050a054c00b18762582001c0030152002c4b040a98006260c058897b015205ec44040b181521b8c5b4893f016e13bc4bc40a9836206d449f8b6912f5000e00180a9017a2da405840bd81522be4059c2b115d102c60058a94815b002c54640a9800606cc0238499015206dc00c808126a61c1c2f240a980062da400f4003800627d40d980a9008e179c26680b11b96182405640b1899a179c24c89f30b8a222474840ad80ae27ba054c8a313e5000e00180a902ae498c1b3871f15b902a600184d123021c7c3d287cf0be20d8c26886e305be19fc2e286b300161fe454a80b715bd000e1b184d10366419c0548ae723024b9408d87a70f46170c2e286b30d721f6c896800281534ca483340a180162a4204ac00721ad023e2548007034d022e0b3816a808715d4006402f8146375c015c2cf1bd1001e00f83e70086022c61d8ba70bf6007420d812524c62efc04e8367022e006400580e9012a34d400380b10056026c324888f005e4ba408180a10769010e0458c3b174e17ec9318367022a437400980192122045c1f380951a6a010c00380b1112e032c2ae808f0289022e45383e70116045c69a408b801a01140a78491003200941ac8045107201de15582b100e5013e0a78045801a02a4022808b009e133426789ad00522512027c0b3134216d424c800b1036207c03b855b0dda05343d387a30f521e3c3ed877f0f361f4c05685c71312013c25280bd018a268a05ec77f0b6a127c67a909d076e10cc218842d031202f42bd83fb0ed61dec3e280bf0006165c302860709f502fe2bd85a11b1e148c23b404f808e02cc005896700ee156c4d280c51346127c67a909d076e0f54219923d017e49fc34081c5009e26b2062c3210c69022e04580b2817f03bc4a240b38166282405f8019036e127c080811e817f02cc5048029168e2ce430480b314122d044d481b3169232d400c81b70eaa4d4c07f813281672d1c98d8b4100ee133c4d4849921d61e9c3ed878f03660c8407685ef240211e43198b390866180c89a40a9838e01da045c2af00ef299c8578077097e02a453684d10986272c0458a64815301dc85784cf246e272a03bc0d1139600a44aa807300ee0fc40c78a6080ef29b406889cb00e625548c087a30f361e9c3c980c5068a42bc06680a914ca0354059921500ee049c05f8a6281ab034400c89ca815303444e580c5068a007485780b3015103460628141009603141a2801d215e034413640c5a15e031400e8955019a09b40688a5301aa00a42258a6c81ab42bc062801d04da0344529807312aa272c09484cf22e6027413040d1a15e25540398223053a28e2062c0cd01a20db41b789cb14da17a49328a65008e001c06240d194a601cc4aa80cd01a200a453686570bd2483a068ca53019a4b1c4e540cd801a035a04dc55301361c0a063c03102bd030603887b701b902fe3048495064d029618a80a481632da405840b786ce498a058c0070df102b6305831b0ab618da054c4d7026a05dc25b81610851028e01b803481431da43b28733216202845bf8fe30f923c4a050c2bd1ecd022e059808a813f03b41a9403780ce00041d983e900a200dc04f80bb1069027e03383e9006e00fc000805108a20ecc08c80bb0b723c2c0408f7d05aa3ecc00691068133117476040978d26087a049c16f0b81023e06480f5149e020a042c04700fb0784112867a80db0dd468d40439a6a0692013c461004d0096012804314120aac4a34043855e0ab44a2403781520002011c0231f21000601a83eb008600d47e4801d1f961714783820100162dcc7e483d507d23efc028854317da00dc3dd87c301121bec39987bd1a8a391c00083c108f611f47e18427199e3f1c2328fcc809b0bcc044404387be00d601a8def105a374c01a8def00860f7469a4043806a37bc021841b1b75010e01a8def009a37c404b8042809b00d42038dee8087105c6fb4035806a00746fd4035876600d4036804300fa37dc1d98457009a37cc06d819480fb0ecc20f803480db0ecc01a8def0112107c2388df6809b)) (q (ReplayFast.packedGroup 6 0x400a804d000a435c52740058006004c0038047000206ec37c88312216070c86e80330109000e0348015009a00040dd8e990f6e03840384001800200dc00a80430102013a000c00301be0054021804107ce055411a8013001215cc10980050002076409f800f00363e42000c0150ae60f9c021804100aa000402c9281037a114c0464009809e01d401540019f2200541f383dd21a20002001c019000e03a41a2801500860f74020823d01de001402785730012000c02b8039001a027413191cf00a60dbc154803d0046005c013829f0041003600a8043008200640038005009e15cc004800303d20f7413780af007a008c00b8027003a14943394009802a010c0208019000e00140278573106203bc074834507ba01544c880d30e6e00d4158850f0c56003404e8263239e002403f86cf0d821b241b7921300224a04883804908a6012a008c6a1084e1782006c0150086010400c8007000a264402a804f042603bc009826f01ce016c006805107a6484c008809701e900161ee80a3004a00bc01d85250faa0f4c3b48031000a1c3c0f4806b008900660aa801580be00640168ba7005200dc01681bb1876020493190dd06ce1afc00a81f72326035c4198103111e0c5438f8a448053086c02f8007005a06ec41890d7024603f400981c30052017202fc05f005a0204088405f805a017c931802d00da048202fc02d24c600b41b381bb26a60302016c063005a2a9c027402d8082028c01b8025005a31fc10d81a0805309d401440038116000a02ec07d0005011e13a804680b71fac0014059a5ce000a02bc27500f5015613a85ae800300040b1405384ea17b2028c82f0005012e0008862807f09d4384403d84ea21e201cc27515d900d62cf80028067361c001403180023c22017c0011e0d00b60008f1080570004782402780023ca2012c0011e25008e0008dd880430004776401d800238b200bc0011e8100361118002801718040014009850a000a002c001006a3c241658f0680030074004803f002e001c0008013010e008405581c3008a01dc005800d26620f74002802f24f600b2006c009007e005c0038013001a021c005800100463cb401080ab0386011403b80090002053c65580348047106c010c009007e005c00c8007002603a4039800d01ae011c043800104e609bc1a28223044a070c012802100b604a48b140178002002401f8121000a0f9c03980510b8a04ea004c1e90002002c10d83dd00124cc400b82d51109005e0028f8905c23de2004c00104360f7400581e90046033c00b8009177e4cc400483dd000a00040168027005600d2016c0051f960b3c7cc402787ba00b4005852703961cac3b58027059e3d8c20f840d1f8e3f0494b84a5094e308c7e14027801600b429381cb0e621c341ee8005254a0f4c7c9400987ba009c16785cf0002301c0028de91f3239043de80090e61009e29880010086062a004c7170e1a002472040178002086c0f483dd00164cc400b800505c63de2011c005006201c4003801d104a1c14011400981920022011c0050196031c02c809a802f0b3c16d8088800b00140cc803907b6001601980050002005c1f3801d004e02d411a826d0446008c6928120804f001400b801d0066000410981d503a6009c39c805e804f069c31e80d9001e004c1e68026802f002c01980050002086c029800724c6007405a800f007a005c39c403d808a0004325814f006a00f410782ef028d00f6095803d2216012c6348256806700cc002911f003a48d49664033808e0014000821b07ce0074109854d00aa17540a88033020e00e4007824723b9015600281a701b203ca029c00100a60224176828c809b010c037400582da001401cc0010241001601c80051a3500fe000803e807300e400085cf03fe020a01fc1ff03fa00d201cc0c3009a4cfa000c001007e00e41ef8054807300e405d8007007e000403380a305c20b3c02e403f807e00e60008053006d00061ef800b00724cc41f4805700ce028c1678061003a00e47cc8f9500022efc7b0857d00ca0fac7cb40658c5e1714049400187d2015c00e83eb0001018602b8067014620440324057807e002c01c933100ae01e400280610bf501e600e803900f20fac047407987d2055c03980ab012201e202bc3e9003a002c01c806701460b9c0618ec31c3200142ea85270b5a1cb437e809522fe3b0402b9284812b189c02192851d8100fe01f811881230394152408f8132171476182f30295000601c806700020b3c7cc8f951c823e5c31785c502e10196033833b000101767c684511f15015e760862f1d790156033800105c20b3c7c4405385c20632028c35d105100e603381fd014500a600181bb008e2e9c05b8081111600a40ac8081005206ec4458057016e2e9c5b480390362014402980b900aa2dac5988b61163604a415c8315057d01560d88055165e2d7c58c812902e603e4048875080ab13440d885e900aa2ca457f831500b901562f4842f0d86125c5854053937a263c4df842f133501465b48ba7016e06ec4458039010200a49318057053a03dc0d8871f133a265c4c3831524bd00e6040802924c6064c14e80f7129225042178942805306ec04a9352800700e404f8003068a00a4056806515d202f41bc836f13da4b1c0624029974e0282001c09f0052000c6b4809f0052) (ReplayFast.packedGroup 1 0xf801507d6000c00a804302ba0002001c0050426000c0008013000e0054880803f0016070a002c003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27402 : (runProg 6 (evenMask 217) (s27402,get4 s27402 0) p27402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h92 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,Z7723,(R u1 Z3 1)⟩,⟨(R u24 Z983 24),(R Z5135 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1906 102),Z6135,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6831,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4256,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1176 u88 88),(R (R Z5307 u112 112) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2210,Z6280,Z2210,Z2210⟩,⟨Z3201,Z7058,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4552,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1381,(R Z5604 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2527 113),Z6499,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z7225 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4810 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1551 u90 90),Z5990,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,(R Z7574 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4008 u72 72),Z7759,(R u65 Z30 65)⟩,⟨Z1048,Z5193,Z1048,Z1048⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6168,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3062 127),(R Z6902 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4322,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1194 24),Z5350,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u76 Z2278 76),Z6348,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3224,(R Z7112 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4700 u120 120),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u26 Z1409 26),(R Z5659 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2545 49),Z6547,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7245 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4851 u72 72) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,Z6027,Z1659,Z1659⟩,⟨(R Z2778 u38 38),Z6696,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3756,Z7618,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,Z7811,(R u65 Z65 65)⟩,⟨(R u24 Z1078 24),Z5220,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2122,(R Z6198 u82 82),Z2122,Z2122⟩,⟨Z3109,Z6961,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5408 u112 112),Z1280,Z1280⟩,⟨(R u42 Z2349 42),Z6432,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z4755 u72 72),Z671,Z671⟩,⟨Z1497,(R (R Z5747 u112 112) u120 120),Z1497,Z1497⟩,⟨(R u49 Z2596 49),Z6570,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3551,(R Z7285 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),Z6063,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,Z6727,Z2860,Z2860⟩,⟨Z3799,(R Z7644 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R Z5260 u103 103),Z1096,Z1096⟩,⟨(R u42 Z2146 42),(R Z6224 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3153 127),Z7028,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4500 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1299 26),Z5453,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6464 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7183 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,(R Z4784 u72 72),Z709,Z709⟩,⟨(R u26 Z1518 26),(R Z5861 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2670 u36 36),Z6611,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,Z7413,Z3632,Z3632⟩⟩,⟨⟨Z965,(R Z5080 u103 103),Z965,Z965⟩,⟨(R u100 Z1858 100),Z6098,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2961,(R Z6767 u92 92),Z2961,Z2961⟩,⟨Z3864,(R Z7684 u92 92),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3982 u72 72),Z7728,(R u1 Z8 1)⟩,⟨(R u24 Z987 24),(R Z5145 u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6147,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3024 63),Z6837,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4272,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R Z5311 u120 120),Z1181,Z1181⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨Z3209,Z7080,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4636 u103 103) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1389 u92 92),(R (R Z5628 u103 103) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2531 113),Z6516,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z7229 u82 82) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z738 15),(R Z4827 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5996,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,Z7578,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4034 u72 72) u112 112),Z7764,(R u1 Z36 1)⟩,⟨Z1057,(R Z5200 u103 103),Z1057,Z1057⟩,⟨(R u102 Z1975 102),(R Z6176 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3085,(R Z6907 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z282 102),(R Z4340 u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1198 24),Z5367,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2303,Z6408,Z2303,Z2303⟩,⟨Z3228,(R Z7117 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),(R Z4714 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R Z5695 u120 120),Z1468,Z1468⟩,⟨(R u49 Z2549 49),Z6552,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R Z7252 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4856 u72 72) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2789 102),Z6704,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3761,Z7627,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4148,Z7834,(R Z87 u82 82)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R Z2133 u106 106),(R Z6203 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3120 u92 92),(R Z6977 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4454 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1286 u90 90),(R Z5413 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2355 42),Z6438,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3254 127),Z7158,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4766 u72 72),Z691,Z691⟩,⟨Z1503,(R Z5751 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z6583,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R Z7289 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z875 26),Z5061,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1817 u103 103),Z6071,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2912,Z6742,Z2912,Z2912⟩,⟨Z3813,(R Z7649 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4212,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1122,(R Z5265 u120 120),Z1122,Z1122⟩,⟨(R u42 Z2150 42),(R Z6230 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3164 127),Z7036,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨(R u26 Z1303 26),Z5462,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6474 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7191 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R (R Z4791 u72 72) u103 103),Z715,Z715⟩,⟨Z1529,(R (R Z5870 u112 112) u120 120),Z1529,Z1529⟩,⟨(R u100 Z2681 100),Z6616,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3641,Z7442,Z3641,Z3641⟩⟩,⟨⟨Z970,Z5086,Z970,Z970⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6104 u82 82),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u26 Z2978 26),Z6808,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3874,Z7688,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u72 72),Z7736,(R u65 Z21 65)⟩,⟨Z1006,Z5178,Z1006,Z1006⟩,⟨(R u102 Z1957 102),Z6152,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3037 63),Z6875,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4298 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R Z5323 u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2242,Z6311,Z2242,Z2242⟩,⟨Z3214,Z7101,Z3214,Z3214⟩⟩,⟨⟨(R u76 Z600 76),Z4676,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1395 26),Z5646,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2535 113),Z6524,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7235 u82 82) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z4836 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6012,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z6683,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,Z7587,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u72 72),Z7768,(R u1 Z40 1)⟩,⟨Z1065,(R Z5205 u120 120),Z1065,Z1065⟩,⟨(R Z2002 u40 40),(R (R Z6188 u82 82) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3092,(R Z6914 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u102 Z292 102),(R Z4358 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1202 24),Z5371,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2326,Z6414,Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z7123,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4722 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1473,(R Z5706 u120 120),Z1473,Z1473⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z7256 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4891 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u120 120),Z6710,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3765,(R Z7633 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4178 u120 120),Z7841,(R u1 Z104 1)⟩,⟨(R u24 Z1088 24),Z5246,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2138 42),(R Z6214 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3124,Z6983,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4464,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),Z5417,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2364,Z6448,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z4771 u72 72),Z695,Z695⟩,⟨(R u26 Z1507 26),(R (R Z5828 u103 103) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2633 113),Z6591,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7332 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z940,(R Z5069 u112 112),Z940,Z940⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6084,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2943 113),(R Z6751 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,(R Z7662 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4236,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1126 u88 88),Z5298,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u42 Z2154 42),Z6244,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3182,(R Z7042 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z496 76),Z4536,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1307 26),Z5502,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2478 u40 40),(R Z6480 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7200 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,(R (R Z4796 u72 72) u120 120),Z719,Z719⟩,⟨Z1536,Z5959,Z1536,Z1536⟩,⟨Z2688,Z6623,Z2688,Z2688⟩,⟨Z3647,Z7482,Z3647,Z3647⟩⟩,⟨⟨Z974,(R Z5098 u112 112),Z974,Z974⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z6821 u92 92),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨Z3879,Z7694,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u72 72),Z7755,(R u65 Z25 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5188 u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6160,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3051 127),Z6891,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4306,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1190 24),Z5341,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2254 42),Z6334,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3220,Z7106,Z3220,Z3220⟩⟩,⟨⟨(R u76 Z609 76),Z4688,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1401,(R Z5650 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7239 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4845 u72 72) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,Z6022,Z1629,Z1629⟩,⟨Z2768,Z6691,Z2768,Z2768⟩,⟨Z3729,Z7595,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,Z7796,(R u1 Z44 1)⟩,⟨Z1074,Z5211,Z1074,Z1074⟩,⟨(R u42 Z2089 42),(R Z6192 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3097,Z6935,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z308 15),Z4366,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),Z5403,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨(R u63 Z3240 63),Z7127,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4732,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R Z5740 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2575 113),Z6564,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7279 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4899 u72 72) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1782,(R Z6054 u92 92),Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6714 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R Z7640 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,Z7848,(R u65 Z118 65)⟩,⟨(R u24 Z1092 24),(R Z5254 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2142 42),(R Z6219 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3136 63),Z6990,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4484 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1295 26),Z5443,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2384,(R Z6455 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3262 127),Z7171,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z703,(R (R Z4780 u72 72) u112 112),Z703,Z703⟩,⟨(R u26 Z1512 26),Z5855,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3616,Z7361,Z3616,Z3616⟩⟩,⟨⟨Z951,Z5073,Z951,Z951⟩,⟨(R u100 Z1854 100),Z6092,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2953 113),(R Z6759 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R Z7678 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4244 u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R u42 Z2159 42),Z6260,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3194,(R Z7049 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z4544 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,(R Z5506 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z6490 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7217 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z723,(R Z4801 u72 72),Z723,Z723⟩,⟨Z1546,Z5970,Z1546,Z1546⟩,⟨Z2700,Z6656,Z2700,Z2700⟩,⟨Z3663,(R Z7568 u92 92),Z3663,Z3663⟩⟩,⟨⟨Z979,Z5116,Z979,Z979⟩,⟨(R Z1894 u38 38),Z6128,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3013 u90 90),(R Z6826 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3884,Z7709,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3958 u112 112),Z7724,(R u1 Z4 1)⟩,⟨Z984,Z5137,Z984,Z984⟩,⟨(R u102 Z1907 102),Z6139,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z200 1),Z4264,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z5308 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2212,Z6283,Z2212,Z2212⟩,⟨Z3202,Z7062,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z550 79),(R Z4628 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R Z5605 u120 120),Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6500,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4811 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),Z5991,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,(R Z7575 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u72 72) u103 103),Z7761,(R u65 Z31 65)⟩,⟨Z1051,Z5195,Z1051,Z1051⟩,⟨(R u102 Z1967 102),(R Z6170 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3063 127),(R Z6904 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4324,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1195 24),Z5352,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6402 u92 92),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3225,(R Z7113 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4708,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1412,(R Z5660 u120 120),Z1412,Z1412⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7246 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),(R Z4853 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6028,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),Z6698,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,Z7814,(R u65 Z66 65)⟩,⟨(R u24 Z1079 24),Z5221,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2128,(R Z6199 u82 82),Z2128,Z2128⟩,⟨Z3111,Z6970,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z343 79),(R Z4440 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5409 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2351,Z6434,Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7135,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4756 u72 72),Z688,Z688⟩,⟨Z1499,(R Z5748 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6571,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R Z7286 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5057,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z6064,Z1791,Z1791⟩,⟨(R u24 Z2863 24),(R Z6731 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3800,(R Z7646 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,Z5262,Z1110,Z1110⟩,⟨(R u42 Z2147 42),(R Z6226 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3154 127),Z7029,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4502 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1300 26),Z5458,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6470 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7185 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4786 u72 72),Z710,Z710⟩,⟨(R u26 Z1519 26),(R Z5864 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2671 u36 36),Z6612,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3633,(R Z7424 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z966,Z5082,Z966,Z966⟩,⟨(R u100 Z1859 100),Z6099,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2965,Z6774,Z2965,Z2965⟩,⟨Z3866,(R Z7685 u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u72 72),Z7729,(R u1 Z18 1)⟩,⟨(R u24 Z988 24),Z5146,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6148,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3025 63),Z6842,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4284 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1183 24),Z5312,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2238,(R Z6302 u92 92),Z2238,Z2238⟩,⟨Z3210,Z7081,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4640 u103 103) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1390 u92 92),(R Z5640 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2532 113),Z6519,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R (R Z7232 u82 82) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z741 15),(R Z4832 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5999,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6675,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7582,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4036 u72 72) u112 112),Z7765,(R u1 Z37 1)⟩,⟨Z1058,Z5202,Z1058,Z1058⟩,⟨Z1989,(R Z6182 u82 82),Z1989,Z1989⟩,⟨Z3086,(R Z6908 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z283 102),Z4348,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1199 24),Z5368,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2315,Z6410,Z2315,Z2315⟩,⟨Z3229,Z7118,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),(R Z4716 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1469,(R (R Z5702 u112 112) u120 120),Z1469,Z1469⟩,⟨(R u49 Z2550 49),Z6555,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z7253 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4857 u72 72),Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6035 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2796 102),Z6706,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3762,Z7629,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4168,Z7836,Z88⟩,⟨Z1083,(R Z5243 u112 112),Z1083,Z1083⟩,⟨(R Z2134 u106 106),(R Z6204 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3121 u92 92),(R Z6980 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4456 u112 112),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1287,(R Z5414 u112 112),Z1287,Z1287⟩,⟨Z2358,Z6440,Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4767 u72 72),Z692,Z692⟩,⟨Z1504,Z5752,Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z6584,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R Z7290 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z887,Z5062,Z887,Z887⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6079,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2920 49),Z6744,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3816,(R Z7650 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4230,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5266,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2151 42),(R Z6231 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3165 127),(R Z7038 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4512,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u26 Z1304 26),Z5463,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2475 u40 40),(R Z6475 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3271 63),(R Z7194 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,(R Z4793 u72 72),Z716,Z716⟩,⟨Z1530,(R Z5872 u120 120),Z1530,Z1530⟩,⟨Z2682,Z6619,Z2682,Z2682⟩,⟨Z3642,Z7475,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z971 24),Z5087,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6106,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u42 Z2979 42),Z6817,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3875,Z7691,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u72 72),Z7737,(R u65 Z22 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5183 u112 112),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1958 102),Z6155,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3045 127),Z6880,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4300 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1187 24),(R Z5324 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2243 42),Z6312,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3216,Z7102,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z602 76),(R Z4680 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1396 26),(R (R Z5647 u112 112) u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2536 113),Z6532,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3373,(R (R Z7236 u82 82) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R Z4837 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6015,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z6684,Z2750,Z2750⟩,⟨Z3719,Z7588,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u72 72),Z7783,(R u1 Z41 1)⟩,⟨Z1070,Z5206,Z1070,Z1070⟩,⟨Z2083,(R Z6189 u82 82),Z2083,Z2083⟩,⟨Z3094,(R Z6915 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u102 Z293 102),(R Z4360 u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1203 24),Z5372,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2339,Z6415,Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z7124,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4724 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R Z5728 u103 103) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6560,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z7260 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4894 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨Z2806,Z6711,Z2806,Z2806⟩,⟨Z3767,(R Z7637 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4180 u120 120),Z7844,(R u65 Z115 65)⟩,⟨(R u24 Z1089 24),Z5247,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u42 Z2139 42),(R Z6215 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3126 63),Z6987,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4468,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1292 26),Z5432,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u42 Z2367 42),(R Z6450 u92 92),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),Z7163,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R Z4772 u72 72),Z696,Z696⟩,⟨Z1508,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2634 113),Z6592,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R Z7340 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z948,(R Z5070 u120 120),Z948,Z948⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6087,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2946 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3829,(R Z7673 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4238 u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5299 u112 112),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u42 Z2155 42),(R Z6246 u92 92),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3185,(R Z7043 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4538 u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1308 26),(R (R Z5503 u112 112) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2479 u40 40),(R Z6482 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3294 127),(R Z7201 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z720,(R Z4797 u72 72),Z720,Z720⟩,⟨Z1540,(R Z5962 u82 82),Z1540,Z1540⟩,⟨(R u100 Z2689 100),Z6624,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3649,Z7485,Z3649,Z3649⟩⟩,⟨⟨(R u24 Z975 24),(R Z5099 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1886,(R Z6122 u92 92),Z1886,Z1886⟩,⟨Z2992,(R Z6823 u92 92),Z2992,Z2992⟩,⟨Z3880,Z7695,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4005 u72 72),Z7756,(R u65 Z27 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5189 u112 112),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6163,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3056 127),Z6895,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,Z4308,Z244,Z244⟩,⟨(R u24 Z1191 24),Z5347,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6336,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3221,(R Z7107 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4692,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1403,(R Z5651 u120 120),Z1403,Z1403⟩,⟨(R u49 Z2542 49),Z6538,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7240 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4846 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6023,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2774 u38 38),Z6692,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3733,Z7596,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4126,Z7804,(R u1 Z45 1)⟩,⟨Z1075,Z5216,Z1075,Z1075⟩,⟨(R u42 Z2090 42),(R Z6194 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3099,Z6944,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z309 15),Z4368,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5404 u112 112),Z1273,Z1273⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5741,Z1494,Z1494⟩,⟨(R Z2593 u82 82),Z6566,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3517,(R Z7282 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4900 u72 72) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1786 u36 36),(R Z6055 u92 92),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6719 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R Z7641 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,Z7850,(R u65 Z126 65)⟩,⟨Z1093,(R Z5255 u120 120),Z1093,Z1093⟩,⟨(R u42 Z2143 42),(R Z6220 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4492,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1296 26),(R Z5450 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2394 102),(R Z6456 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),Z7172,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,(R (R Z4781 u72 72) u120 120),Z704,Z704⟩,⟨(R u26 Z1513 26),Z5856,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨Z3618,Z7387,Z3618,Z3618⟩⟩,⟨⟨Z952,Z5075,Z952,Z952⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6094,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2955 113),(R Z6761 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3860,(R Z7679 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4250,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1168,(R Z5303 u112 112),Z1168,Z1168⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨Z3197,(R Z7050 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4546,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1357,(R Z5507 u120 120),Z1357,Z1357⟩,⟨(R u49 Z2524 49),(R Z6492 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7222 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R Z4802 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1547 u90 90),Z5978,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2706 49),Z6659,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R Z7569 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z980,(R Z5124 u120 120),Z980,Z980⟩,⟨(R Z1896 u38 38),Z6130,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6827 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3885,Z7718,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3978 u72 72),Z7725,(R u1 Z6 1)⟩,⟨Z985,Z5143,Z985,Z985⟩,⟨(R Z1923 u103 103),Z6140,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3019 63),Z6835,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4268,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5309 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2217,Z6290,Z2217,Z2217⟩,⟨Z3203,Z7063,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R Z4632 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1383,Z5606,Z1383,Z1383⟩,⟨(R u113 Z2529 113),Z6512,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R (R Z7227 u82 82) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R Z4812 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5992,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,(R Z7576 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u72 72),Z7762,(R u65 Z32 65)⟩,⟨Z1052,Z5196,Z1052,Z1052⟩,⟨(R u102 Z1968 102),(R Z6172 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3068,(R (R Z6905 u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z273 u38 38),Z4326,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1196 24),(R Z5360 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2295,(R Z6404 u92 92),Z2295,Z2295⟩,⟨Z3226,(R Z7115 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z4710 u112 112) u120 120),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6550,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7247 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),(R Z4854 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6031,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2787 102),Z6700,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3759,Z7623,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,Z7817,(R u65 Z68 65)⟩,⟨(R u24 Z1080 24),Z5235,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2130 u106 106),(R Z6200 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3118,(R Z6971 u92 92),Z3118,Z3118⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4448,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1283 u90 90),Z5411,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2352,Z6435,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4757 u72 72),Z689,Z689⟩,⟨Z1500,(R Z5749 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7287 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5058,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z6067,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u24 Z2872 24),(R Z6736 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3810,(R Z7647 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z139,Z4208,Z139,Z139⟩,⟨Z1111,Z5263,Z1111,Z1111⟩,⟨(R u42 Z2148 42),(R Z6227 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3162 127),Z7030,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4504 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1301 26),(R Z5460 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6471 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7186 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R Z4787 u72 72),Z711,Z711⟩,⟨Z1520,(R Z5865 u112 112),Z1520,Z1520⟩,⟨(R Z2672 u36 36),Z6614,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3635,(R Z7429 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z967,(R Z5084 u112 112),Z967,Z967⟩,⟨(R u100 Z1860 100),Z6100,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u26 Z2969 26),Z6776,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3868,(R Z7686 u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u72 72),Z7730,(R u65 Z19 65)⟩,⟨(R u24 Z989 24),Z5147,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6150,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3031 63),Z6843,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4292,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1184 24),Z5316,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2240,(R Z6304 u92 92),Z2240,Z2240⟩,⟨Z3212,(R Z7095 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u76 Z593 76),(R Z4644 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1392 u92 92),Z5641,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2533 113),Z6520,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R Z7233 u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4834 u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6008,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),Z6676,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,Z7583,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u72 72) u120 120),Z7766,(R u1 Z38 1)⟩,⟨Z1063,Z5203,Z1063,Z1063⟩,⟨(R Z1998 u40 40),(R Z6184 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3087,(R Z6912 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z290,Z4352,Z290,Z290⟩,⟨(R u24 Z1200 24),(R Z5369 u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2317,Z6411,Z2317,Z2317⟩,⟨(R u63 Z3232 63),Z7120,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4718 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R Z5704 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z6556,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7254 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4858 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2798 102),Z6707,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3763,Z7631,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,Z7837,(R u1 Z91 1)⟩,⟨Z1086,(R Z5244 u120 120),Z1086,Z1086⟩,⟨Z2135,(R Z6210 u82 82),Z2135,Z2135⟩,⟨(R Z3122 u92 92),(R Z6981 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4458 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1289 26),(R Z5415 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u42 Z2360 42),Z6442,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3256 127),Z7160,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4768 u72 72),Z693,Z693⟩,⟨(R u26 Z1505 26),(R Z5823 u103 103),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2624 113),Z6587,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R Z7291 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z917,Z5067,Z917,Z917⟩,⟨(R u100 Z1846 100),Z6080,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R Z7651 u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4232,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5267,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u42 Z2152 42),(R Z6232 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3166 127),(R Z7040 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4524 u103 103),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1305 26),(R Z5496 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2476 u40 40),(R Z6476 u92 92),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7197 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z717,(R Z4794 u72 72),Z717,Z717⟩,⟨Z1534,Z5955,Z1534,Z1534⟩,⟨(R u100 Z2683 100),Z6620,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3644,Z7479,Z3644,Z3644⟩⟩,⟨⟨Z972,Z5091,Z972,Z972⟩,⟨(R u100 Z1864 100),Z6118,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u26 Z2980 26),(R Z6818 u92 92),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3876,Z7692,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4000 u72 72),Z7744,(R u65 Z23 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5185,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1959 102),Z6156,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3049 127),(R Z6889 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4302 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1188 24),Z5325,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2245 42),Z6314,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3218,Z7104,Z3218,Z3218⟩⟩,⟨⟨(R u76 Z604 76),(R Z4681 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u26 Z1398 26),(R Z5648 u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R Z7237 u82 82) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z4838 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨Z2753,Z6686,Z2753,Z2753⟩,⟨Z3722,Z7592,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4048 u72 72),Z7786,(R u1 Z42 1)⟩,⟨Z1071,Z5207,Z1071,Z1071⟩,⟨(R u42 Z2084 42),(R Z6190 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3095,(R Z6916 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z294 u72 72),Z4362,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1207 24),(R (R Z5393 u103 103) u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4726 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,Z5738,Z1479,Z1479⟩,⟨(R u113 Z2572 113),Z6562,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z7261 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z768 15),(R Z4897 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6050,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6712,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3769,(R Z7638 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,Z7845,(R u65 Z116 65)⟩,⟨(R u24 Z1090 24),Z5252,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2140 42),(R Z6216 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3127 63),Z6988,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1293 26),(R Z5439 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2382 102),(R Z6452 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z7166,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z4773 u72 72),Z697,Z697⟩,⟨Z1510,(R (R Z5834 u103 103) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6595,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7351,Z3613,Z3613⟩⟩,⟨⟨Z949,Z5071,Z949,Z949⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6088,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2947 113),(R Z6753 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3830,(R Z7674 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4240 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1129,(R Z5300 u120 120),Z1129,Z1129⟩,⟨(R u42 Z2156 42),(R Z6248 u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3186,(R Z7047 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z512,(R Z4540 u112 112),Z512,Z512⟩,⟨(R u26 Z1311 26),(R Z5504 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2509 49),(R Z6484 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z721,(R Z4798 u72 72),Z721,Z721⟩,⟨Z1541,(R Z5964 u82 82),Z1541,Z1541⟩,⟨(R u100 Z2693 100),Z6626,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3651,Z7488,Z3651,Z3651⟩⟩,⟨⟨(R u24 Z976 24),Z5100,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1892 u38 38),(R Z6124 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3002,(R Z6824 u92 92),Z3002,Z3002⟩,⟨Z3881,Z7696,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u72 72),Z7757,(R u65 Z28 65)⟩,⟨Z1023,(R Z5190 u120 120),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6164,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3057 127),Z6900,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4312,Z247,Z247⟩,⟨(R u24 Z1192 24),(R Z5348 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u100 Z2276 100),Z6342,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3222,(R Z7108 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z613 76),(R Z4694 u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u26 Z1405 26),Z5652,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2543 49),Z6539,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7243 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R Z4847 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),Z6024,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2776 u38 38),Z6694,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3735,Z7607,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,Z7807,(R u65 Z62 65)⟩,⟨Z1076,(R Z5218 u112 112),Z1076,Z1076⟩,⟨Z2109,(R Z6195 u82 82),Z2109,Z2109⟩,⟨Z3100,Z6945,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z315 15),Z4424,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1274,(R Z5405 u120 120),Z1274,Z1274⟩,⟨Z2347,Z6430,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7132,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4752 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R Z5743 u112 112),Z1495,Z1495⟩,⟨Z2594,Z6567,Z2594,Z2594⟩,⟨Z3525,(R Z7283 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),(R Z6056 u92 92),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),Z6720,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R Z7642 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,Z7851,(R u65 Z127 65)⟩,⟨Z1094,Z5256,Z1094,Z1094⟩,⟨(R u42 Z2144 42),(R Z6222 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3151 127),Z6996,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1297 26),(R Z5451 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6459 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3264,(R (R Z7176 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z705,(R Z4782 u72 72),Z705,Z705⟩,⟨Z1516,(R Z5859 u112 112),Z1516,Z1516⟩,⟨(R Z2668 u36 36),Z6607,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,Z7389,Z3619,Z3619⟩⟩,⟨⟨Z960,Z5076,Z960,Z960⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6095,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2956 113),(R Z6762 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7680 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4252,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1171,(R Z5304 u120 120),Z1171,Z1171⟩,⟨Z2191,Z6272,Z2191,Z2191⟩,⟨Z3198,(R Z7051 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4548,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z6495,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z7223 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z4807 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1548 u90 90),(R Z5982 u92 92),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2707 49),Z6660,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3666,(R Z7572 u92 92),Z3666,Z3666⟩⟩,⟨⟨(R u24 Z981 24),Z5127,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1897,Z6131,Z1897,Z1897⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6828 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3902,Z7719,Z3902,Z3902⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3980 u72 72),Z7726,(R u1 Z7 1)⟩,⟨Z986,(R Z5144 u112 112),Z986,Z986⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6146,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3023 63),Z6836,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4270,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z5310 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,Z6292,Z2236,Z2236⟩,⟨Z3208,Z7067,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4634 u103 103) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1388 u92 92),Z5607,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2530 113),Z6515,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R (R Z7228 u82 82) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z734 15),(R Z4826 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5994,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z6670,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3699,(R Z7577 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u72 72),Z7763,(R u65 Z34 65)⟩,⟨Z1053,Z5197,Z1053,Z1053⟩,⟨(R u102 Z1969 102),(R Z6174 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3071,(R Z6906 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z281,Z4328,Z281,Z281⟩,⟨(R u24 Z1197 24),(R Z5365 u103 103),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2300,Z6406,Z2300,Z2300⟩,⟨Z3227,(R Z7116 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z618,(R (R Z4712 u112 112) u120 120),Z618,Z618⟩,⟨Z1452,(R (R Z5683 u103 103) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6551,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7251 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4855 u72 72) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2788,Z6703,Z2788,Z2788⟩,⟨Z3760,Z7626,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,Z7833,(R u65 Z70 65)⟩,⟨Z1081,Z5236,Z1081,Z1081⟩,⟨(R Z2131 u106 106),(R Z6202 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3119 u92 92),(R Z6972 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u24 Z359 24),Z4452,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1285 u90 90),(R (R Z5412 u112 112) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2354 42),Z6436,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3253 127),Z7151,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R (R Z4765 u72 72) u120 120),Z690,Z690⟩,⟨(R u26 Z1501 26),(R Z5750 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2610 49),Z6580,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7288 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5060,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z6068,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2880 u40 40),Z6737,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3811,(R Z7648 u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,Z4210,Z141,Z141⟩,⟨Z1112,(R Z5264 u112 112),Z1112,Z1112⟩,⟨(R u42 Z2149 42),(R Z6228 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3163 127),Z7033,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨(R u26 Z1302 26),(R Z5461 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,(R Z4788 u72 72),Z714,Z714⟩,⟨Z1528,(R (R Z5869 u112 112) u120 120),Z1528,Z1528⟩,⟨(R Z2673 u36 36),Z6615,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3639,(R Z7431 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z969,(R Z5085 u120 120),Z969,Z969⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6102 u82 82),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u42 Z2977 42),(R Z6806 u92 92),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3873,(R Z7687 u92 92),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u72 72),Z7731,(R u65 Z20 65)⟩,⟨Z990,(R (R Z5168 u103 103) u112 112),Z990,Z990⟩,⟨(R u102 Z1956 102),Z6151,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z3036 63),Z6844,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4296,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1185 24),Z5322,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨Z3213,Z7097,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z595 76),(R Z4648 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1393,(R Z5643 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6522,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z7234 u82 82) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4835 u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6011,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6680,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,Z7584,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4040 u72 72) u120 120),Z7767,(R u1 Z39 1)⟩,⟨Z1064,(R Z5204 u112 112),Z1064,Z1064⟩,⟨(R Z2001 u40 40),(R (R Z6186 u82 82) u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3091,(R Z6913 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u102 Z291 102),(R Z4356 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1201 24),(R Z5370 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,Z6412,Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z7122,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4720 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5705 u120 120),Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z6558,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z7255 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2799 102),Z6708,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3764,Z7632,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4176 u112 112),Z7839,(R u1 Z92 1)⟩,⟨(R u24 Z1087 24),Z5245,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2137 42),(R Z6212 u82 82),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3123 u92 92),Z6982,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4460 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1290 26),(R Z5416 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u42 Z2361 42),Z6446,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3257 127),Z7161,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4769 u72 72),Z694,Z694⟩,⟨(R u26 Z1506 26),(R (R Z5824 u103 103) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,(R Z7292 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨(R u100 Z1848 100),Z6083,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2940 113),(R Z6748 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R Z7655 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4234,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5289 u103 103) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u42 Z2153 42),Z6242,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3177,(R (R Z7041 u82 82) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z486 76),Z4532,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1306 26),(R Z5499 u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2477,(R Z6479 u92 92),Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R Z7198 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z718,(R (R Z4795 u72 72) u112 112),Z718,Z718⟩,⟨Z1535,Z5956,Z1535,Z1535⟩,⟨(R u100 Z2687 100),Z6622,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3645,Z7481,Z3645,Z3645⟩⟩,⟨⟨Z973,Z5096,Z973,Z973⟩,⟨(R u100 Z1868 100),Z6119,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z6819 u92 92),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,⟨Z3878,Z7693,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u72 72),Z7754,(R u65 Z24 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5186,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6159,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3050 127),Z6890,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4304 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1189 24),Z5326,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2248,Z6332,Z2248,Z2248⟩,⟨Z3219,Z7105,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z606 76),(R Z4684 u120 120),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1399,(R Z5649 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7238 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4843 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),Z6019,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2764,Z6688,Z2764,Z2764⟩,⟨Z3725,Z7594,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,Z7793,(R u1 Z43 1)⟩,⟨Z1072,Z5210,Z1072,Z1072⟩,⟨(R u42 Z2086 42),(R Z6191 u82 82),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3096,(R Z6934 u92 92),Z3096,Z3096⟩⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨Z1235,(R (R Z5394 u103 103) u120 120),Z1235,Z1235⟩,⟨Z2343,Z6418,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z7126,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4728 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5739 u112 112),Z1481,Z1481⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R Z7278 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,(R Z7639 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,Z7846,(R u65 Z117 65)⟩,⟨(R u24 Z1091 24),Z5253,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2141 42),(R Z6218 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3128 63),Z6989,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1294 26),(R Z5440 u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u102 Z2383 102),(R Z6454 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z7169,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4778 u72 72),Z702,Z702⟩,⟨(R u26 Z1511 26),(R Z5853 u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2636 113),Z6598,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,Z7356,Z3614,Z3614⟩⟩,⟨⟨Z950,Z5072,Z950,Z950⟩,⟨(R u100 Z1852 100),Z6091,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2952 113),(R Z6754 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,(R Z7677 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4242 u120 120),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1130 24),Z5301,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2157 42),Z6256,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3191,(R Z7048 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z530 15),(R Z4542 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1313 26),(R Z5505 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u49 Z2510 49),(R Z6488 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7216 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z722,(R Z4800 u72 72),Z722,Z722⟩,⟨Z1542,Z5968,Z1542,Z1542⟩,⟨(R Z2695 u120 120),Z6627,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3661,(R Z7567 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u24 Z977 24),Z5101,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1893 u38 38),Z6127,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3012 u106 106),(R Z6825 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3883,Z7703,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4007 u72 72),Z7758,(R u65 Z29 65)⟩,⟨Z1046,(R Z5191 u120 120),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6166,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6901 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,Z4318,Z261,Z261⟩,⟨(R u24 Z1193 24),(R Z5349 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6344,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3223,(R Z7109 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4696 u112 112),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u26 Z1407 26),(R Z5655 u103 103),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2544 49),Z6540,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7244 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R Z4848 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6026,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2777 u38 38),Z6695,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3739,Z7611,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,Z7808,(R u65 Z63 65)⟩,⟨(R u24 Z1077 24),(R Z5219 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2121,(R Z6196 u82 82),Z2121,Z2121⟩,⟨Z3108,(R Z6959 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5406,Z1277,Z1277⟩,⟨Z2348,Z6431,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4753 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z5746,Z1496,Z1496⟩,⟨(R u49 Z2595 49),Z6568,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3550,(R Z7284 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4902 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),Z6060,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6721,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3795,(R Z7643 u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,Z7852,(R u65 Z128 65)⟩,⟨Z1095,Z5257,Z1095,Z1095⟩,⟨(R u42 Z2145 42),(R Z6223 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3152 127),Z7027,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1298 26),Z5452,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6460 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7177 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R Z4783 u72 72),Z708,Z708⟩,⟨(R u26 Z1517 26),(R Z5860 u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2669,Z6608,Z2669,Z2669⟩,⟨Z3620,(R Z7411 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z964,Z5077,Z964,Z964⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6096,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3863,(R Z7681 u92 92),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4254,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1174,Z5306,Z1174,Z1174⟩,⟨Z2203,Z6276,Z2203,Z2203⟩,⟨Z3200,(R Z7052 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4550,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1366,(R Z5595 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R Z7224 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4809 u72 72) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1549 u90 90),Z5986,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2717 49),Z6663,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3680,(R Z7573 u92 92),Z3680,Z3680⟩⟩,⟨⟨(R u24 Z982 24),(R Z5134 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1905 102),Z6132,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6829,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3926,Z7722,Z3926,Z3926⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27402 ok27402)
