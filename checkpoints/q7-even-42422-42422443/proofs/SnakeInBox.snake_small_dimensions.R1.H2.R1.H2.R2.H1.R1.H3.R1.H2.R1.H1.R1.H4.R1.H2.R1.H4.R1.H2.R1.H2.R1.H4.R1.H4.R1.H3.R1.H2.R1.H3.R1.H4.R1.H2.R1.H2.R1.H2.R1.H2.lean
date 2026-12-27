import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s39629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 8560136001704948105224) (lf 57349)) (node (lf 51131384569877) (lf 900809546141335580) (lf 8560235107285029503032) (lf 51131384569877)) (node (lf 1423205656265465884) (lf 100067235512366) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1843423) (lf 1004392886789505044) (lf 1843423) (lf 1843423))) (node (node (lf 40133315338247) (lf 3490065) (lf 7748524300655548481548) (lf 40133315338247)) (node (lf 10805780625) (lf 131954482479180) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 882796792805621798) (lf 1908841) (lf 1908841))) (node (node (lf 3154239495) (lf 3227973) (lf 7453376399873705295892) (lf 3154239495)) (node (lf 1053937981793255562) (lf 8043744265628499492880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190345) (lf 981894675969966152) (lf 15101190345) (lf 15101190345)) (node (lf 16175194319) (lf 909830485197799484) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910023) (lf 3285391) (lf 7748524314949199642662) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 1134990677303197720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991305) (lf 860280996443275272) (lf 991305) (lf 991305)) (node (lf 16577781975) (lf 1062977070374420584) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 8658067569) (lf 6124985642184786214924) (lf 1597575)) (node (lf 121506840682637) (lf 12886237248) (lf 8707773033276978577468) (lf 121506840682637)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 891817739512496148) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3473695) (lf 7231862348601457147924) (lf 110511187370117)) (node (lf 160535408844834) (lf 1135026965952036954) (lf 160535408844834) (lf 160535408844834)) (node (lf 13490512009) (lf 7600923349557583544374) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803273) (lf 860290894329774122) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224996691971784716) (lf 3391821) (lf 8560054952304818077732) (lf 1224996691971784716)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 963883575726948428) (lf 6107619411) (lf 6107619411)) (node (lf 1657395039200706664) (lf 990899682979577924) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1253401) (lf 3416479) (lf 7453367404769078444074) (lf 1253401)) (node (lf 66524816023577) (lf 95667980976156) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 1004418174752014344) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 6567707497755597504520) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 17248952545) (lf 6789149493632830849036) (lf 4630683653)) (node (lf 778267) (lf 16644333688) (lf 8707809066472044118084) (lf 778267)) (node (lf 581699) (lf 119859653066816) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1062930883168428052) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3260715) (lf 7305676346494193844244) (lf 11476770955)) (node (lf 15503646887) (lf 8264843985735028801552) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 9150449853951027707962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3359067) (lf 7305757420083579682852) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 9150368770466037219352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241804357) (lf 1135043453861691468) (lf 6241804357) (lf 6241804357)) (node (lf 7986896947) (lf 990900776048754758) (lf 7986896947) (lf 7986896947))) (node (node (lf 101715631349897) (lf 89619861962768) (lf 7453367409167124955186) (lf 101715631349897)) (node (lf 1515673) (lf 7379517370382741323804) (lf 1515673) (lf 1515673)) (node (lf 53332555816989) (lf 747674510333100044) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 6936723444023752441864) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 8117396131735627300876) (lf 4764803079)) (node (lf 1564815) (lf 1008911880586788928) (lf 8707908153360427843666) (lf 1564815)) (node (lf 1630279) (lf 15033172044) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 945860936114782244) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3277113) (lf 8117396136133673811988) (lf 9887797105876965343236)) (node (lf 1908873) (lf 9150404794865009737744) (lf 1908873) (lf 1908873)) (node (lf 51132458639373) (lf 1008911876090331200) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 909832140437930040) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1220629) (lf 3162467) (lf 8707854084876131860516) (lf 1220629)) (node (lf 12416491669) (lf 8265006119719660945432) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951382) (lf 9150666047623862812768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582629) (lf 1062972121162809418) (lf 16980582629) (lf 16980582629))) (node (node (lf 12550643867) (lf 864780748853870616) (lf 8117414170323392626744) (lf 12550643867)) (node (lf 103916399583387) (lf 927827290380402716) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 909804096918732812) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050813) (lf 8117369107938839773192) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 90119) (lf 2056439) (lf 7748515291257270468616) (lf 90119)) (node (lf 85837127663781805736280076) (lf 927848736091652124) (lf 8707908139066776682552) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 11677564974) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1004396185324437524) (lf 1843297) (lf 1843297))) (node (node (lf 40133852274697) (lf 3293461) (lf 8117477196528920117260) (lf 40133852274697)) (node (lf 15101075617) (lf 981897981551394894) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 909818390569893926) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892722831) (lf 3211591) (lf 8707773011286746021908) (lf 13892722831)) (node (lf 25841409253391) (lf 9150593946049359642640) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190289) (lf 1135017065582264392) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 1044957721713770556) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838659603) (lf 3457393) (lf 8560280133385698639910) (lf 5838659603)) (node (lf 135801968418983) (lf 9298086838244058185752) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510157849) (lf 846751503112175624) (lf 6510157849) (lf 6510157849)) (node (lf 2039929) (lf 6567671468958578475016) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 8658034785) (lf 7305577262904345001996) (lf 1335443)) (node (lf 121508719730837) (lf 622627) (lf 8560280145480326545468) (lf 121508719730837)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 909808494965243924) (lf 1876131) (lf 1876131))) (node (node (lf 13490069641) (lf 3195173) (lf 8707601874500905631764) (lf 13490069641)) (node (lf 1351813) (lf 1117024662070427760) (lf 1351813) (lf 1351813)) (node (lf 128106595131529) (lf 9150485880549023481910) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1004410480452206634) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956873) (lf 3359055) (lf 7453286336677250744356) (lf 9731956873)) (node (lf 16174669969) (lf 109961363914776) (lf 16174669969) (lf 16174669969)) (node (lf 63227757748243) (lf 981902372551442508) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194345) (lf 1044942872669577284) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759285257) (lf 3359103) (lf 8560181056392919564330) (lf 31337759285257)) (node (lf 1515703) (lf 109961632350236) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 1044940126038065160) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255266875) (lf 7453151213295266594824) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 8707610877302113878028) (lf 13221568645)) (node (lf 1319067) (lf 1008913530592428078) (lf 8560199086184591867974) (lf 1319067)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1004396186398179364) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3408175) (lf 7231925398996240449556) (lf 11476885643)) (node (lf 11208532105) (lf 105562780467216) (lf 11208532105) (lf 11208532105)) (node (lf 1053962173398212802) (lf 1116994970222952506) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 909832140035276850) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3539291) (lf 8560136017098110894116) (lf 5570453523)) (node (lf 12550824083) (lf 819738700165857304) (lf 12550824083) (lf 12550824083)) (node (lf 761877) (lf 9298122896727891165262) (lf 761877) (lf 761877)) (node (lf 2023667) (lf 1044957722384859206) (lf 2023667) (lf 2023667))) (node (node (lf 828746454143238280) (lf 981874338628845584) (lf 8707746006181656166450) (lf 828746454143238280)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 860285394758287372) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227422780) (lf 8707610875103090622472) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 7305757406889440149516) (lf 9597689991)) (node (lf 4362346525) (lf 963880284506996808) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 990882084351082532) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3244349) (lf 7305757411287486660628) (lf 86321394720907)) (node (lf 58827831894059) (lf 900799095412162576) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249052438445024641036) (lf 8265069192104676802624) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554371817700) (lf 1004418177973239864) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946361877) (lf 3342691) (lf 8707664934791293583398) (lf 1946361877)) (node (lf 1548437) (lf 900803493458673688) (lf 1548437) (lf 1548437)) (node (lf 712777) (lf 105014367084580) (lf 712777) (lf 712777)) (node (lf 138555110080740) (lf 1044950569250971730) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 12550627467) (lf 927848735823216664) (lf 7453367412465659838520) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1134992876326453276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 1004418175020449804) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980353213) (lf 7231952413996934955016) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 8560181037701221892104) (lf 1106053)) (node (lf 103914386186389) (lf 1080971123422527516) (lf 8560172059089269456956) (lf 103914386186389)) (node (lf 16980123837) (lf 131953073193006) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564941984) (lf 1004400583371014164) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9740205143286557491204) (lf 3391773) (lf 8707809035685718540300) (lf 9740205143286557491204)) (node (lf 352291) (lf 1135020368882270286) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 7084369475098456277038) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 990896932522786854) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3342663) (lf 8560280123490093989908) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 7084252369413516525592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079569) (lf 8043744296414825070664) (lf 16175079569) (lf 16175079569)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 3252619) (lf 6936804527508742930474) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9150548914451132366872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1004410478170505224) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 7305541231908302716936) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 8707529812508821061644) (lf 872488965)) (node (lf 8117414157133615939732) (lf 14362632278) (lf 8560181070686570725444) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 119859250413626) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3326245) (lf 7305658332095684329492) (lf 1006739467)) (node (lf 56628540203047) (lf 6715299469142098378768) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 1135007169977614390) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 945860936517435434) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715085) (lf 3539279) (lf 7231952429390097743908) (lf 10805715085)) (node (lf 16174817425) (lf 119856968712216) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970954113218) (lf 1008926169741606988) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248952557) (lf 1062972120760156228) (lf 17248952557) (lf 17248952557))) (node (node (lf 3825410057) (lf 3473791) (lf 8560280135584721895466) (lf 3825410057)) (node (lf 106115288719513) (lf 119857237147676) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191345281055680184474) (lf 1062924286098661384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 8707529810309797806088) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 8560054939110678544396) (lf 11074183301)) (node (lf 1826977) (lf 107214866579514) (lf 8707809067571555745862) (lf 1826977)) (node (lf 5167980613) (lf 119860189937736) (lf 5167980613) (lf 5167980613)) (node (lf 15638241477) (lf 846766896274964516) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3162419) (lf 8117369114535909539860) (lf 1155085)) (node (lf 1908903) (lf 117657408552976) (lf 1908903) (lf 1908903)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 1044940128856637490) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3342685) (lf 7748515306650433257508) (lf 12013707411)) (node (lf 12416606357) (lf 7084387477402337886232) (lf 12416606357) (lf 12416606357)) (node (lf 5839151175) (lf 9150593980134220103758) (lf 5839151175) (lf 5839151175)) (node (lf 16577880275) (lf 1004418179181199434) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946378259) (lf 878287699444989976) (lf 8707755013380910923826) (lf 1946378259)) (node (lf 33539064487979) (lf 9150449837458353291292) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 882782497342480396) (lf 8389402717) (lf 8389402717)) (node (lf 16980599021) (lf 7453250292487068925960) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 8707709956493916209164) (lf 11208351879)) (node (lf 6509830169) (lf 1080973874818842696) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 136353267253326) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1062954526426628132) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174300680324) (lf 3408193) (lf 8560136008302017871892) (lf 79174300680324)) (node (lf 10994736874783047434250) (lf 8265042144118633463824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339945998) (lf 9150548936441364922432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 1062954527768805432) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312403) (lf 3309929) (lf 8707691956389057855526) (lf 10537312403)) (node (lf 31339772796967) (lf 8265042148516679974936) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 1004379691844468744) (lf 8120967255) (lf 8120967255)) (node (lf 7986896951) (lf 1062972121699680338) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 8707746009480191049784) (lf 1286173)) (node (lf 1548349) (lf 8043744272225569259548) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 1044940126306500620) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 8117396129536604045320) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1597573) (lf 1958079) (lf 8560280116893024223240) (lf 1597573)) (node (lf 121508719730843) (lf 12215148598) (lf 8560181066288524214332) (lf 121508719730843)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 860290892853379092) (lf 876647) (lf 876647))) (node (node (lf 10268778631) (lf 3522845) (lf 6125057704176870785044) (lf 10268778631)) (node (lf 1400995) (lf 1117010368419266646) (lf 1400995) (lf 1400995)) (node (lf 12101532526851584983048) (lf 1116988373153185838) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905372803301) (lf 1062954526560845862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3244363) (lf 6936723459416915230756) (lf 9346855575561)) (node (lf 11745419407) (lf 8043483061248158040088) (lf 11745419407) (lf 11745419407)) (node (lf 131956429406352) (lf 8265123239698251857992) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 1004413780731969604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 3187075) (lf 8707691958588081111082) (lf 12282159239)) (node (lf 1515577) (lf 8855446045267516456984) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 909801897895477256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018089) (lf 8559919828922833928200) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1409392645) (lf 17249050817) (lf 7453223273088327909388) (lf 1409392645)) (node (lf 270363) (lf 15033720928) (lf 8560199085085080240196) (lf 270363)) (node (lf 17248559293) (lf 138550948364346) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3309863) (lf 6567806583544469602324) (lf 5033517067)) (node (lf 12282355879) (lf 8264825971336519286800) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918146) (lf 9150593966940080570422) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 1062954526829281322) (lf 16040960235) (lf 16040960235))) (node (node (lf 1319057) (lf 3424599) (lf 8117396144929766834212) (lf 1319057)) (node (lf 63225878470707) (lf 138548666662936) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 1117015860944044108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974505) (lf 945864786217418822) (lf 1974505) (lf 1974505))) (node (node (lf 101715094462601) (lf 878285499884830736) (lf 8707691962986127622194) (lf 101715094462601)) (node (lf 136901614297241) (lf 138548935098396) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 7305649318299359805448) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1105927) (lf 3326211) (lf 6936804511016068513804) (lf 1105927)) (node (lf 1826971) (lf 105564055633984) (lf 8707809069770579001418) (lf 1826971)) (node (lf 109964384813188) (lf 138551887888456) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906676901) (lf 891817740586237988) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3326259) (lf 7231952420594004721684) (lf 42333143965709)) (node (lf 1908901) (lf 136349106503696) (lf 1908901) (lf 1908901)) (node (lf 59929625469003) (lf 9150485886046581620800) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 882806686598291512) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013756563) (lf 3473761) (lf 8707755005684329529380) (lf 12013756563)) (node (lf 1466533) (lf 7379562404179991855128) (lf 1466533) (lf 1466533)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 1044946177043005514) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 13087473688) (lf 8560280139982768406578) (lf 6107389979)) (node (lf 67623924883483) (lf 7896107269240841109532) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057693) (lf 891817738975625228) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 7231925392399170682888) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3375377) (lf 8117450174931155845132) (lf 13356032135)) (node (lf 10805813401) (lf 119859854393420) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489772093634) (lf 136353804124246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 860288695038050342) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3522881) (lf 7748515297854340235284) (lf 1171471)) (node (lf 129204361715851) (lf 1134986279256686608) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893197967) (lf 9150666030031676768320) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 1004410481660166204) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 3195245) (lf 8707709970787567370278) (lf 10537312389)) (node (lf 65424633258007) (lf 963853888912982040) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120885273) (lf 860277697908342792) (lf 8120885273) (lf 8120885273)) (node (lf 16712130775) (lf 1062970471157170268) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 10940022812) (lf 8117477220718175928376) (lf 18143888187405)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 1062926485121916940) (lf 794719) (lf 794719)) (node (lf 974959) (lf 7305757404690416893960) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 8707709954294892953608) (lf 90117)) (node (lf 51131384569869) (lf 900827138327379996) (lf 8707809059874974351416) (lf 51131384569869)) (node (lf 12953559227) (lf 102266258800686) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035))) (node (node (lf 40133852209159) (lf 3522833) (lf 8560181039900245147660) (lf 40133852209159)) (node (lf 12953329817) (lf 136350381572172) (lf 12953329817) (lf 12953329817)) (node (lf 1646665) (lf 138553095848026) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1004410480183771174) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301985295) (lf 3293509) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 1053944578863022218) (lf 8265105194513416765456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174932169) (lf 1008916274136842312) (lf 16174932169) (lf 16174932169)) (node (lf 16175194287) (lf 1004418178241675324) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 3375473) (lf 8707755006783841157158) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 7896134288639582126104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 598041) (lf 860285394489851912) (lf 598041) (lf 598041)) (node (lf 16577781943) (lf 5460866824533992112136) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 8658067553) (lf 6789068428839538032652) (lf 1204363)) (node (lf 121508719763613) (lf 13087801408) (lf 8117513251714218213436) (lf 121508719763613)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 3490079) (lf 7453223277486374420500) (lf 13490004101)) (node (lf 1315106069256880132) (lf 1080987068958376032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 1004406082405629994) (lf 16712081641) (lf 16712081641))) (node (node (lf 1224996691971784712) (lf 3457357) (lf 8707628904894762926116) (lf 1224996691971784712)) (node (lf 1581231) (lf 100065759117336) (lf 1581231) (lf 1581231)) (node (lf 7718232147) (lf 981897974504865868) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107241) (lf 990899676537126980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 3473789) (lf 8560172049193664806954) (lf 13745439023113)) (node (lf 1405189058262908952) (lf 100066027552796) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139091) (lf 990896930509520904) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 6789068426640514777096) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630814725) (lf 17248952513) (lf 6936723446222775697420) (lf 4630814725)) (node (lf 188431) (lf 16644595832) (lf 8560280149878373056580) (lf 188431)) (node (lf 614467) (lf 123158187999296) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1062972117538930708) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3309867) (lf 7453250299084138692628) (lf 13624254603)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 7896107285733515526202) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 882803389875388466) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3391835) (lf 7453331372673524531236) (lf 5570207763)) (node (lf 12550856883) (lf 6863008534118911098904) (lf 12550856883) (lf 12550856883)) (node (lf 6241804309) (lf 8043744299713359953998) (lf 6241804309) (lf 6241804309)) (node (lf 8255332435) (lf 1004423676470984774) (lf 8255332435) (lf 8255332435))) (node (node (lf 6789122479188201341064) (lf 107212048007184) (lf 7748515314347014651954) (lf 6789122479188201341064)) (node (lf 2039993) (lf 9150404801462079504412) (lf 2039993) (lf 2039993)) (node (lf 6241869901) (lf 1004393985764278284) (lf 6241869901) (lf 6241869901)) (node (lf 70926889492541) (lf 7231871349203642138632) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 8560117989505461846028) (lf 4764852231)) (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8707908158857985982556) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 16107044940) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 945846088077295652) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797112474236461066) (lf 3391803) (lf 8560117993903508357140) (lf 9887797112474236461066)) (node (lf 1044936279761125512) (lf 864770298393133072) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551661581) (lf 1080969471202000960) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 909828286174543928) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944596496403) (lf 3195235) (lf 8707908128071660404772) (lf 15944596496403)) (node (lf 1515685) (lf 8855301930079440338968) (lf 1515685) (lf 1515685)) (node (lf 1108007568553853078) (lf 105012488036360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072825) (lf 990907373118521426) (lf 2072825) (lf 2072825))) (node (node (lf 14698127515) (lf 900827138058944536) (lf 8560136028093227171896) (lf 14698127515)) (node (lf 138001394393259) (lf 963856087936237596) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726917660) (lf 1004413776973873164) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224653533) (lf 8560090965708674318344) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 2056431) (lf 8117450172732132589576) (lf 155655)) (node (lf 85837127663780156267462668) (lf 963877533110681628) (lf 7305793462074738245692) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 113261375242286) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695200) (lf 801722101760671764) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9739988966106397196292) (lf 3424537) (lf 8560199054298754662412) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 1008919579315667022) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7047028807) (lf 136355548954736) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757368004680) (lf 945860936248999974) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11745222795) (lf 3227975) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 61026049810471) (lf 85772107743256) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079625) (lf 7896134315027861192776) (lf 16175079625) (lf 16175079625)) (node (lf 16040911023) (lf 1062954528037240892) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 3482023) (lf 8707908129171172032550) (lf 5838921751)) (node (lf 135801968418967) (lf 8043744270026546003992) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967193) (lf 882780298319224840) (lf 8120967193) (lf 8120967193)) (node (lf 8121147497) (lf 6789032397843495747592) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 7453151215494289850380) (lf 1597587)) (node (lf 121508719730829) (lf 1335372) (lf 8707854098070271393852) (lf 121508719730829)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351))) (node (node (lf 13490135177) (lf 3227941) (lf 6789149498030877360148) (lf 13490135177)) (node (lf 1876133) (lf 1135043458626453624) (lf 1876133) (lf 1876133)) (node (lf 15638012041) (lf 927841584031563830) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 891817740988891178) (lf 1925227) (lf 1925227))) (node (node (lf 1187983) (lf 3408207) (lf 7748434241857140441124) (lf 1187983)) (node (lf 1581201) (lf 10201169944) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222074355730) (lf 1008923970718318668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974511) (lf 1044957722250641476) (lf 1974511) (lf 1974511))) (node (node (lf 1677893641) (lf 3383707) (lf 8117477213021594533930) (lf 1677893641)) (node (lf 12416639129) (lf 10469605404) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855819) (lf 1044909887320743944) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 6936741460621285212172) (lf 10000375941)) (node (lf 1319063) (lf 107214598144054) (lf 8707773038774536716358) (lf 1319063)) (node (lf 1663171) (lf 13422395464) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 860285396368900132) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624369291) (lf 3440943) (lf 7305712375291212873748) (lf 13624369291)) (node (lf 15637733541) (lf 109960827043856) (lf 15637733541) (lf 15637733541)) (node (lf 981897982089117834) (lf 7896134307331279798330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 909824987639660594) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 3178845) (lf 8707709969688055742500) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 7600878297068635340824) (lf 16308986035) (lf 16308986035)) (node (lf 565269) (lf 8265123242996786741326) (lf 565269) (lf 565269)) (node (lf 2056435) (lf 1062958376529264710) (lf 2056435) (lf 2056435))) (node (node (lf 828750302635278472) (lf 981891930814890000) (lf 7453376416366379712562) (lf 828750302635278472)) (node (lf 136902151184537) (lf 864776895462899740) (lf 136902151184537) (lf 136902151184537)) (node (lf 51133398229021) (lf 1004400582834143244) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 6789167505832317108232) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 7453331359479384997900) (lf 10134560903)) (node (lf 6509830173) (lf 981894683016511560) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 119860592590926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1004423674189283364) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3277117) (lf 7453331363877431509012) (lf 86321394720901)) (node (lf 58827831861259) (lf 7600959357463881646096) (lf 58827831861259) (lf 58827831861259)) (node (lf 12249124504285601153036) (lf 9150512907644345892928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554573168868) (lf 990896933730746424) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10182728842672787832836) (lf 3178857) (lf 6936804525309719674918) (lf 10182728842672787832836)) (node (lf 1351829) (lf 7600959361861928157208) (lf 1351829) (lf 1351829)) (node (lf 991319) (lf 107764958093380) (lf 991319) (lf 991319)) (node (lf 2023543) (lf 1044957723190165586) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 963859940656201752) (lf 7748515317645549535288) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 7896134290838605381660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 990896930777956364) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104127525053) (lf 7305739390291907379208) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1138821) (lf 2023647) (lf 8707754990291166740488) (lf 1138821)) (node (lf 121506572230805) (lf 1116999920441557020) (lf 8707746011679214305340) (lf 121506572230805)) (node (lf 139101174472861) (lf 136351119769646) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 828743699524943892) (lf 843877) (lf 843877))) (node (node (lf 9740205143287027277830) (lf 3440925) (lf 8560280119092047478796) (lf 9740205143287027277830)) (node (lf 417827) (lf 1008923970718318659) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 9150404811357684154414) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 990883183862710310) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 3424585) (lf 8707854076080038838292) (lf 13892968591)) (node (lf 11745452199) (lf 702645109854011416) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406408) (lf 8265105225299742343240) (lf 131956429406408) (lf 131956429406408)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3424633) (lf 7231952432688632627242) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 9298122867041077215256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 891817738707189768) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 7453115184498247565320) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 6789140486433576091660) (lf 1409359877)) (node (lf 8117414157133615939724) (lf 14362894422) (lf 8707755023276515573828) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 123157785346106) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 990896931314827284) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3162407) (lf 7453232284685629177876) (lf 2885787659)) (node (lf 10846928735012479320070) (lf 7084234350616960499728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174317131) (lf 8265069186607118663734) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266859) (lf 1004423674591936554) (lf 8255266859) (lf 8255266859))) (node (node (lf 10805715085) (lf 3195219) (lf 7305739405685070168100) (lf 10805715085)) (node (lf 131954281660560) (lf 123155503644696) (lf 131954281660560) (lf 131954281660560)) (node (lf 981902380672499858) (lf 1117012562409111628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974509) (lf 909835989198389318) (lf 1974509) (lf 1974509))) (node (node (lf 84626873552489231146975240) (lf 3506559) (lf 8707908131370195288106) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 123155772080156) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1062972116733624328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 6789140484234552836104) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 6936777489418304241676) (lf 13221666949)) (node (lf 1269911) (lf 1008908582051905594) (lf 8560280150977884684358) (lf 1269911)) (node (lf 6778593349) (lf 123158724870216) (lf 6778593349) (lf 6778593349)) (node (lf 15638241445) (lf 882810541331480612) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 3227955) (lf 8560090972305744085012) (lf 15944059559947)) (node (lf 15637733513) (lf 119856431841296) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 9298167921729048674362) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 1062954527366152242) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3318163) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 1515699) (lf 7379535382582227583000) (lf 1515699) (lf 1515699)) (node (lf 7986667591) (lf 8265123247394833252438) (lf 7986667591) (lf 7986667591)) (node (lf 16577880243) (lf 990902981514461258) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 10200834072) (lf 7748542335944778924082) (lf 3959660571)) (node (lf 33539064487963) (lf 9298023790048298139676) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321693) (lf 882810539720867852) (lf 6510321693) (lf 6510321693)) (node (lf 16980599005) (lf 8560054936911655288840) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 7305793435686459179020) (lf 13355835527)) (node (lf 4362346513) (lf 1117002671837872200) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 138552290541646) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831))) (node (node (lf 85771571798154) (lf 3440961) (lf 8707709960891962720276) (lf 85771571798154)) (node (lf 10994736881380117200906) (lf 9150485859658302554128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339913230) (lf 8855446067257749012544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 1062972119954849848) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321931657349) (lf 3342697) (lf 7231970444888118886438) (lf 86321931657349)) (node (lf 31339772698647) (lf 9150485864056349065240) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272537) (lf 860268901815189512) (lf 6510272537) (lf 6510272537)) (node (lf 7986667575) (lf 1044956072647655516) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1080971123154092056) (lf 7748524324844804292664) (lf 33537051025429)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944732) (lf 1044912086343999500) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 8560117987306438590472) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1138823) (lf 9445859000902036996286) (lf 8707854069482969071624) (lf 1138823)) (node (lf 88521223348365) (lf 12214362166) (lf 8707755018878469062716) (lf 88521223348365)) (node (lf 532543) (lf 109963377180726) (lf 532543) (lf 532543)) (node (lf 942183) (lf 882810540257738772) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3359007) (lf 6567779561946705330196) (lf 110511187370119)) (node (lf 1466531) (lf 1008926176385433690) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 9150593962542034059310) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 1062972118746890278) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143082815497) (lf 3260747) (lf 6789167521225479897124) (lf 18143082815497)) (node (lf 16040452263) (lf 8264843990133075312664) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069697294480) (lf 9150566955237920948296) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657386792662171752) (lf 945863686705791044) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642887) (lf 3219847) (lf 7231970447087142141994) (lf 14429642887)) (node (lf 35737953558553) (lf 9150593950447406153752) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 1004413776705437704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 8707493781512778776584) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483134469) (lf 17249018097) (lf 7748371178268217606156) (lf 2483134469)) (node (lf 270351) (lf 15033172035) (lf 8707773037675025088580) (lf 270351)) (node (lf 17248559289) (lf 109964048269376) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 1044916484390510612) (lf 1990819) (lf 1990819))) (node (node (lf 80396297311661228071944203) (lf 3326247) (lf 6789167512429386874900) (lf 80396297311661228071944203)) (node (lf 11745419399) (lf 9150269686876188377104) (lf 11745419399) (lf 11745419399)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 1062942977796333610) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3277145) (lf 8560118002699601379364) (lf 1204243)) (node (lf 11289668611578869858322) (lf 6715398552731947221016) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 761939) (lf 1135030259721961548) (lf 761939) (lf 761939)) (node (lf 2105585) (lf 945864779774967878) (lf 2105585) (lf 2105585))) (node (node (lf 88520954912905) (lf 734172510832263184) (lf 7748479285549995622450) (lf 88520954912905)) (node (lf 1581241) (lf 8264925057125391384604) (lf 1581241) (lf 1581241)) (node (lf 6510321755) (lf 860277698176778252) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 7453223270889304653832) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 7231952416195958210572) (lf 1006706695)) (node (lf 1237135) (lf 107215269232704) (lf 8560280153176907939914) (lf 1237135)) (node (lf 1026930679425286276) (lf 13825065036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876165) (lf 891802892548751396) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932933) (lf 3359031) (lf 7305739396888977145876) (lf 42333143932933)) (node (lf 12416491657) (lf 138548129792016) (lf 12416491657) (lf 12416491657)) (node (lf 51132458688525) (lf 927847081589702720) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 882810542673657912) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14161240211) (lf 3490145) (lf 8560199067492894195748) (lf 14161240211)) (node (lf 1466517) (lf 864774696439644184) (lf 1466517) (lf 1466517)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582643) (lf 1044957722653294666) (lf 16980582643) (lf 16980582643))) (node (node (lf 85232590957988797898440714) (lf 878301993096364056) (lf 8707908135768241799218) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 8043681221830785957916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 891789698409218060) (lf 8389369933) (lf 8389369933)) (node (lf 139105067049149) (lf 7305712368694143107080) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7305658333200028598407) (lf 3408145) (lf 8560172032700990390284) (lf 7305658333200028598407)) (node (lf 10805813393) (lf 123151745384483) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 138552827412566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 860290894061338662) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973575) (lf 3547567) (lf 8117450179329202356244) (lf 1140973575)) (node (lf 129205167022219) (lf 7896134284241535614992) (lf 129205167022219) (lf 129205167022219)) (node (lf 16040714439) (lf 9298276011418640646208) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 891817742196850748) (lf 7449731119) (lf 7449731119))) (node (node (lf 702645114753925252) (lf 3244397) (lf 7305793449980110340134) (lf 702645114753925252)) (node (lf 65424633159703) (lf 981868287690899480) (lf 65424633159703) (lf 65424633159703)) (node (lf 794697) (lf 738665112055087112) (lf 794697) (lf 794697)) (node (lf 16712130743) (lf 1062970465587028060) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477269) (lf 10469531676) (lf 8560199078488010473528) (lf 33537319477269)) (node (lf 1423172670715281436) (lf 9150593952646429409308) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 778331) (lf 1062972117002059788) (lf 778331) (lf 778331)) (node (lf 909407) (lf 7453331357280361742344) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 7305793433487435923464) (lf 155653)) (node (lf 85837127537679366701088780) (lf 89620667269148) (lf 8560280143281303289912) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 105564793733166) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1004393986301149204) (lf 1827031) (lf 1827031))) (node (node (lf 13745036271621) (lf 3391763) (lf 8707754992490189996044) (lf 13745036271621)) (node (lf 15100813465) (lf 136352529055820) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 131956428636256) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487820872) (lf 891817740720455718) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731956875) (lf 3342661) (lf 7748542319452104507412) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 9150548910053085855760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181585) (lf 1080973869248512072) (lf 13893181585) (lf 13893181585)) (node (lf 16040943823) (lf 990895278490615868) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 3408241) (lf 8560199068592405823526) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 8265069170114444247064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991257) (lf 860288693024784392) (lf 991257) (lf 991257)) (node (lf 16577650871) (lf 6051162634893771505672) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 8658067521) (lf 6936642381429482881036) (lf 1335435)) (node (lf 103914386137229) (lf 13423108168) (lf 8560235109484052758588) (lf 103914386137229)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 3522847) (lf 7748371182666264117268) (lf 10268844169)) (node (lf 1315106069256880132) (lf 1117015865977405536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012101) (lf 8855301946572114755638) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 882810541734133802) (lf 16175145161) (lf 16175145161))) (node (node (lf 1224996691971768328) (lf 3490125) (lf 6936777502612443775012) (lf 1224996691971768328)) (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 6107586579) (lf 1008919572671742028) (lf 6107586579) (lf 6107586579)) (node (lf 16175194349) (lf 1004423676336767044) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677910025) (lf 3506557) (lf 8707746001783609655338) (lf 1677910025)) (node (lf 1405189058732695576) (lf 102265050841116) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733439131) (lf 990866691188293640) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 17248821441) (lf 7231871351402665394188) (lf 9463472261)) (node (lf 778255) (lf 16912769148) (lf 8707854102468317904964) (lf 778255)) (node (lf 680003) (lf 131954281152576) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 860278799299035172) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3326251) (lf 8560054943508725055508) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 927843783054819386) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422773267) (lf 3473755) (lf 7748479277853414228004) (lf 3422773267)) (node (lf 12282388627) (lf 7084369463003828371480) (lf 12282388627) (lf 12282388627)) (node (lf 5570600981) (lf 8265105228598277226574) (lf 5570600981) (lf 5570600981)) (node (lf 8255332403) (lf 1044943978019749958) (lf 8255332403) (lf 8255332403))) (node (node (lf 720660063086346376) (lf 927831143100301328) (lf 8117450195821876772914) (lf 720660063086346376)) (node (lf 16711622809) (lf 8264979100320919928860) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 860280996711710732) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 7305658325498614562824) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 8707691942095406694412) (lf 2617434119)) (node (lf 2214830105) (lf 109962102145096) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 16643981388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 1004418176631062564) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 3473723) (lf 8707691946493453205524) (lf 9887797112474035109892)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1116998268757835840) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 945860937456959544) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1677893651) (lf 3228003) (lf 7453250308979743342630) (lf 1677893651)) (node (lf 1515669) (lf 9150449835259330035736) (lf 1515669) (lf 1515669)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040037) (lf 1004423677276291154) (lf 2040037) (lf 2040037))) (node (node (lf 12550627475) (lf 89620398833688) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 102816351084699) (lf 981870486714155036) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 945860934504169484) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980484317) (lf 8707664918298619166728) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 155659) (lf 2056415) (lf 8560172030501967134728) (lf 155659)) (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 7453367414664683094076) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 117659421818926) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 860285395295158292) (lf 17248821469) (lf 17248821469))) (node (node (lf 79791760533807327459983364) (lf 3277083) (lf 8707773006888699510796) (lf 79791760533807327459983364)) (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 138554572243056) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044872) (lf 945847187588923430) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13892706443) (lf 3260743) (lf 8560235087493820203028) (lf 13892706443)) (node (lf 11142112669538808283150) (lf 6715317487938654404632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101141137) (lf 8043708267617806041160) (lf 15101141137) (lf 15101141137)) (node (lf 16040714415) (lf 1062952873400983612) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893331) (lf 3506545) (lf 7231925411090868355114) (lf 10268893331)) (node (lf 135801968320663) (lf 8265105198911463276568) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120770585) (lf 882810539452432392) (lf 8120770585) (lf 8120770585)) (node (lf 66528440295481) (lf 6936606350433440595976) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 8117234002149041668108) (lf 7158066364012550996100)) (node (lf 6936696433977169445004) (lf 622659) (lf 8707908141265799938108) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 12482871354) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 945860935041040404) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3260709) (lf 6936723450620822208532) (lf 7379382255801213173892)) (node (lf 1368103) (lf 5756068777307456864272) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 1008906378532192310) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 909832139498405930) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940489) (lf 3457359) (lf 8117369123332002562084) (lf 9731940489)) (node (lf 1974465) (lf 113259898847256) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 1117010363385823308) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 1062957277017636932) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410069) (lf 3408255) (lf 8560199070791429079082) (lf 3825410069)) (node (lf 16711622839) (lf 113260167282716) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1044957718224109576) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 8117233999950018412552) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 7231889365801174908940) (lf 11074117765)) (node (lf 1319055) (lf 1116999922186387510) (lf 8117513257211776352326) (lf 1319055)) (node (lf 1728707) (lf 113263120072776) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 860288694903832612) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3457327) (lf 7453286327881157722132) (lf 13624500363)) (node (lf 1515687) (lf 9664299024) (lf 1515687) (lf 1515687)) (node (lf 1053955576127045770) (lf 8265069188806141919290) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 945860937054306354) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3277149) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241689621) (lf 8855419053356566134862) (lf 6241689621) (lf 6241689621)) (node (lf 1990867) (lf 1062972120894373958) (lf 1990867) (lf 1990867))) (node (node (lf 828750302635262088) (lf 1116999919636250640) (lf 7748524321546269409330) (lf 828750302635262088)) (node (lf 16711622809) (lf 7600923335263932383260) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 860288693293219852) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050138345532) (lf 7231889363602151653384) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208302727) (lf 3522827) (lf 7748479264659274694668) (lf 11208302727)) (node (lf 2214797329) (lf 1008916278633300040) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 123159127523406) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 1044940127917113380) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 3350935) (lf 7748479269057321205780) (lf 702640716170477700)) (node (lf 10994520702000933650442) (lf 7896107262643771342864) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 990893079467360312) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 3211625) (lf 7231952430489609371686) (lf 86321931657363)) (node (lf 846777896962130068) (lf 7896107267041817853976) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 712729) (lf 860264503768612872) (lf 712729) (lf 712729)) (node (lf 8121147479) (lf 1062964973599031378) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 963877532842246168) (lf 8117450199120411656248) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 8043708243428550230044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295962) (lf 990868890211549196) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513899808129212) (lf 7453313342881852227592) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 2023615) (lf 8560199052099731406856) (lf 1204357)) (node (lf 103914386186381) (lf 1135014318951071772) (lf 7453376421863937851452) (lf 103914386186381)) (node (lf 16980091037) (lf 138550143057966) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 828743701672427540) (lf 876645) (lf 876645))) (node (node (lf 9740205143287027277828) (lf 3473693) (lf 8707854071681992327180) (lf 9740205143287027277828)) (node (lf 1351843) (lf 1008923977362178134) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9150449847353957941294) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 1004423674323501094) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842263877932630150) (lf 3162443) (lf 8707908119275567382548) (lf 7600842263877932630150)) (node (lf 11745452175) (lf 7600761203478323494936) (lf 11745452175) (lf 11745452175)) (node (lf 123159128375440) (lf 9150548940839411433544) (lf 123159128375440) (lf 123159128375440)) (node (lf 70926084186217) (lf 909834889686761540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159251) (lf 3449251) (lf 7453313361573549899818) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8265123213309972791320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 891787499385962504) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 7748263089678137262088) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483101701) (lf 17249050865) (lf 6936714439023520940044) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 14631067738) (lf 7748542345840383574084) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 131953878499386) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 990873288258060308) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3227943) (lf 8560036929110215540756) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 684626313297985552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435877294091) (lf 9150512902146787754038) (lf 43435877294091) (lf 43435877294091)) (node (lf 7181262891) (lf 1044940128319766570) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187981) (lf 3227987) (lf 7453313358275015016484) (lf 1187981)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 1135026961187029068) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952553) (lf 909835982755938374) (lf 17248952553) (lf 17248952553))) (node (node (lf 84122774184073) (lf 3539327) (lf 6936804531906789441586) (lf 84122774184073)) (node (lf 12416639129) (lf 131951865233436) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 860268902083624972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 6936714436824497684488) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 7231925394598193938444) (lf 13221798021)) (node (lf 1269903) (lf 1116994973108994106) (lf 8707854103567829532742) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 882795693293994020) (lf 1941733) (lf 1941733))) (node (node (lf 42332338626571) (lf 3277107) (lf 8707664924895688933396) (lf 42332338626571)) (node (lf 1515685) (lf 123154966773776) (lf 1515685) (lf 1515685)) (node (lf 59928551710789) (lf 9298276008120105762874) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 1062972119552196658) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12013723795) (lf 3375457) (lf 8707745998485074772004) (lf 12013723795)) (node (lf 12685041813) (lf 7896044216647034552344) (lf 12685041813) (lf 12685041813)) (node (lf 103367511432038389123694614) (lf 8855446079352376918102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315731) (lf 990902975072010314) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 10939990040) (lf 8560199075189475590194) (lf 6107144219)) (node (lf 32439015923739) (lf 900805692481929244) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 882782499154460684) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598973) (lf 8707628889501600137224) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 7453367388276404027404) (lf 11208417415)) (node (lf 6509830161) (lf 1135017070347386952) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 860280998456541222) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 3473729) (lf 7305793440084505690132) (lf 85771370446980)) (node (lf 102816082649227) (lf 1008885487811264528) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537345173) (lf 3539307) (lf 7305757421183091310630) (lf 10537345173)) (node (lf 30239992635415) (lf 9298059816646293913624) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885321) (lf 666607518017028104) (lf 8120885321) (lf 8120885321)) (node (lf 16712130803) (lf 1044956066809110620) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025421) (lf 1116999920173121560) (lf 8560181064089500958776) (lf 33537051025421)) (node (lf 68723839311931) (lf 9150548916650155622428) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553499295900) (lf 1044957718492545036) (lf 138553499295900) (lf 138553499295900)) (node (lf 1007727) (lf 8707691939896383438856) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 8707908112678497615880) (lf 1204359)) (node (lf 103914654638229) (lf 12483584058) (lf 7748542341442337062972) (lf 103914654638229)) (node (lf 516155) (lf 12214435894) (lf 516155) (lf 516155)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187))) (node (node (lf 13490004103) (lf 3408159) (lf 6789140490831622602772) (lf 13490004103)) (node (lf 1351717) (lf 1080983770423492698) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 860285396771553322) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035172900632860393480) (lf 3293515) (lf 6936741473815424745508) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 9150287705672744402968) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429357200) (lf 9150593976835685220424) (lf 131956429357200) (lf 131956429357200)) (node (lf 1657395039200723052) (lf 945863680263340100) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429905047) (lf 3375485) (lf 8560136020396645777450) (lf 14429905047)) (node (lf 66524816023607) (lf 9298167903037351002136) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 945860934235734024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712016057) (lf 6051198663690790535176) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630618117) (lf 17249018081) (lf 8560027917512914272268) (lf 4630618117)) (node (lf 778273) (lf 15033983072) (lf 8117513256112264724548) (lf 778273)) (node (lf 9445602264933595545760) (lf 12885524544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 1044957719029415956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3162411) (lf 6936741465019331723284) (lf 9597722763)) (node (lf 15503581351) (lf 85771570872336) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 7600923351756606799930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1062972119015325738) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3293529) (lf 8707691955289546227748) (lf 1543675923)) (node (lf 11289920815357227327522) (lf 7084333434206809341976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 680005) (lf 1117024657037197388) (lf 680005) (lf 680005)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 101715631349909) (lf 878287698908119056) (lf 8560136024794692288562) (lf 101715631349909)) (node (lf 12953526425) (lf 9297942725255005323292) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817037) (lf 738667311078342668) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 8560027915313891016712) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 7453313345080875483148) (lf 1543577607)) (node (lf 1564823) (lf 927847087293972544) (lf 8707854105766852788298) (lf 1564823)) (node (lf 1026930679425286276) (lf 14362001484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876133) (lf 909832139095752740) (lf 1876133) (lf 1876133))) (node (node (lf 9887580933094851559428) (lf 3424567) (lf 7453313349478921994260) (lf 9887580933094851559428)) (node (lf 1515657) (lf 7084369458605781860368) (lf 1515657) (lf 1515657)) (node (lf 59928551710733) (lf 963875879145537600) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 882806688410271800) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 3514795) (lf 8707773020082839044132) (lf 14161436819)) (node (lf 12685090965) (lf 7600923333064909127704) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951430) (lf 8855446081551400173658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2040051) (lf 1062960575552520266) (lf 2040051) (lf 2040051))) (node (node (lf 10537361555) (lf 837759151089598488) (lf 7231970454783723536440) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 8265042150715703230492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 1004411577950584844) (lf 6241755165) (lf 6241755165)) (node (lf 17249050861) (lf 7453286321284087955464) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1122313) (lf 3440913) (lf 8707745985290935238668) (lf 1122313)) (node (lf 12953329821) (lf 123156241842252) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 123159932829786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 882796790993641510) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3178821) (lf 8560172037099036901396) (lf 3154255887)) (node (lf 837765199679471754) (lf 8043708236831480463376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165199) (lf 927851479636213832) (lf 13893165199) (lf 13893165199)) (node (lf 16175194347) (lf 891816086688284732) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 3309933) (lf 8560172046994641551398) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1008889885857775640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991329) (lf 1004392885984198664) (lf 991329) (lf 991329)) (node (lf 16577880279) (lf 1062972122370768988) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 13087506460) (lf 8707773031077955321912) (lf 33537050976269)) (node (lf 1423205656265465914) (lf 9298167905236374257692) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778327) (lf 860277698713649172) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 7748479262460251439112) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2105535) (lf 7453367386077380771848) (lf 286725)) (node (lf 85837127663781805736280084) (lf 107212853313564) (lf 8707854095871248138296) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 109962840309806) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023))) (node (node (lf 40133315338245) (lf 3277077) (lf 7748542315054057996300) (lf 40133315338245)) (node (lf 15100813457) (lf 138551552344140) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 136354475212896) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044900) (lf 909832139229970470) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956871) (lf 3162439) (lf 8560199058696801173524) (lf 9731956871)) (node (lf 1433647) (lf 8265123208911926280208) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 1117002666804346952) (lf 16175079631) (lf 16175079631)) (node (lf 16040943791) (lf 1044940129527726140) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175955) (lf 3441009) (lf 8560235097389424853030) (lf 3691175955)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967241) (lf 860290892048072712) (lf 8120967241) (lf 8120967241)) (node (lf 9150697582724241866934) (lf 6124949611188743929864) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597579) (lf 8658034801) (lf 7231790286609372577804) (lf 1597579)) (node (lf 121506572181645) (lf 13423370312) (lf 8707809062073997606972) (lf 121506572181645)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 909832138022010900) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3178789) (lf 8560027921910960783380) (lf 110511187435657)) (node (lf 1315106069256880132) (lf 1135030264486920288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490495625) (lf 7896107283534492270646) (lf 13490495625) (lf 13490495625)) (node (lf 16712016073) (lf 882798991828877354) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 3539277) (lf 7231925407792333471780) (lf 9731956877)) (node (lf 1974447) (lf 105563317338136) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 1135020364117164108) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 1044942878508122180) (lf 16175194345) (lf 16175194345))) (node (node (lf 31338296188949) (lf 3539325) (lf 7453376411968333201450) (lf 31338296188949)) (node (lf 12953526455) (lf 105563585773596) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 1004423672310235144) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 7231790284410349322248) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10000343173) (lf 9482761497348356702400) (lf 7305658327697637818380) (lf 10000343173)) (node (lf 86441664369572614215221262) (lf 107214061273134) (lf 8707908145663846449220) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 136352327729216) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 860280998322323492) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3359023) (lf 6789203541226405904404) (lf 13624270987)) (node (lf 1368229) (lf 102264245534736) (lf 1368229) (lf 1368229)) (node (lf 129206509461643) (lf 963872580610654266) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3490139) (lf 8117414159328276348964) (lf 5570256915)) (node (lf 16308953267) (lf 7379517368183718068248) (lf 16308953267) (lf 16308953267)) (node (lf 761925) (lf 9150548944137946316878) (lf 761925) (lf 761925)) (node (lf 7718199347) (lf 1044943972181205062) (lf 7718199347) (lf 7718199347))) (node (node (lf 828750302635278484) (lf 927848735286345744) (lf 8560172053591711318066) (lf 828750302635278484)) (node (lf 12953526425) (lf 9150422815860589019164) (lf 12953526425) (lf 12953526425)) (node (lf 6241869853) (lf 765688908842614796) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553884) (lf 7453232278088559411208) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 7231970430594467725324) (lf 4765048839)) (node (lf 2214830097) (lf 927851487487967304) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 16912449612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 990896932388569124) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474236461060) (lf 3506491) (lf 7231970434992514236436) (lf 9887797112474236461060)) (node (lf 32438747488267) (lf 9150449830861283524624) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285601153092) (lf 1135012667535753280) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554573168874) (lf 945857083193573432) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1946329107) (lf 3309923) (lf 7231925408891845099558) (lf 1946329107)) (node (lf 1548453) (lf 9298023787849274884120) (lf 1548453) (lf 1548453)) (node (lf 794711) (lf 105013293342740) (lf 794711) (lf 794711)) (node (lf 2072805) (lf 1044950575089516626) (lf 2072805) (lf 2072805))) (node (node (lf 14698111123) (lf 107212584878104) (lf 7305793459875714990136) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1008892084881031196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 945832893937762316) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980484285) (lf 6936804508817045258248) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056383) (lf 8707745983091911983112) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 1008913529384468508) (lf 7748515319844572790844) (lf 86322065875085)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 15101304993) (lf 801722103908155412) (lf 15101304993) (lf 15101304993))) (node (node (lf 9740205138888510980100) (lf 3375389) (lf 8560235083095773691916) (lf 9740205138888510980100)) (node (lf 319523) (lf 1117005970372755534) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 138555109113976) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 1004418176765280294) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11745222791) (lf 3293511) (lf 8707809040083765051412) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 6862891440528599253016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174882961) (lf 8265069196502723313736) (lf 16174882961) (lf 16174882961)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 3539313) (lf 7453286339975785627690) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 8855401009271242670104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449786056728) (lf 882780300131205128) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 70926621024313) (lf 7231754255613330292744) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 8559955859918876213260) (lf 1089541)) (node (lf 8117288054694580748428) (lf 13825761358) (lf 7453376426261984362564) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 113262180548666) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3309861) (lf 7231871355800711905300) (lf 1138699)) (node (lf 30239724199943) (lf 83572547584016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 1116992771199696950) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 909820589593149482) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940489) (lf 3490127) (lf 6936804524210208047140) (lf 9731940489)) (node (lf 1974417) (lf 117657945423896) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 1135024762163740748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 1062957271447494724) (lf 16175177961) (lf 16175177961))) (node (node (lf 31338296188937) (lf 3441023) (lf 8707773023381373927466) (lf 31338296188937)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1062954524547579912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7453250294686092181516) (lf 13221601413)) (node (lf 1564833) (lf 864793393975787578) (lf 8560235114981610897478) (lf 1564833)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 860290893927120932) (lf 1908965) (lf 1908965))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 7748434233061047418900) (lf 7453250302387237781643)) (node (lf 1368201) (lf 113259361976336) (lf 1368201) (lf 1368201)) (node (lf 1053962173196812426) (lf 9150566947541339553850) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 1004423675128807474) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403094675) (lf 3293533) (lf 7453367401470543560740) (lf 10403094675)) (node (lf 12685090995) (lf 8855256894083166552088) (lf 12685090995) (lf 12685090995)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 1990835) (lf 945866978798223434) (lf 1990835) (lf 1990835))) (node (node (lf 1269787) (lf 1134996725959720976) (lf 8117459203021131530290) (lf 1269787)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 860290892316508172) (lf 6510321741) (lf 6510321741)) (node (lf 14020102025498287898684) (lf 7305676339897124077576) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 8560136003903971360780) (lf 13355786375)) (node (lf 4362346521) (lf 1008916280780783688) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 131955220676686) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577798375) (lf 1044957720103157796) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 3375425) (lf 8117414150532183326740) (lf 702640716170477700)) (node (lf 10994736881380318601250) (lf 8043681215233716191248) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322848423038629232654) (lf 8265105220901695832128) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211051) (lf 1044940129259290680) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268876947) (lf 3228009) (lf 7748461264554416341030) (lf 10268876947)) (node (lf 1499191) (lf 8043681219631762702360) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 630578720997998600) (lf 6510272585) (lf 6510272585)) (node (lf 8121147447) (lf 1062964968028889170) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 981891931351760920) (lf 8560172056890246201400) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 8265069172313467502620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155868) (lf 1004423672578670604) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1335429) (lf 1958111) (lf 8707773004689676255240) (lf 1335429)) (node (lf 121506572230797) (lf 11678277678) (lf 8117459208518689669180) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 102266795671606) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 1004403881905946644) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3490077) (lf 8707908114877520871436) (lf 84122371432583)) (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 7600959373956556062766) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 1044940128051331110) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3195211) (lf 6789149506826970382372) (lf 1187857)) (node (lf 16040452267) (lf 7895909108658213191704) (lf 16040452267) (lf 16040452267)) (node (lf 131955221397648) (lf 9298122893429356281928) (lf 131955221397648) (lf 131955221397648)) (node (lf 13577380161132323242088) (lf 909834883244310596) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642899) (lf 3539321) (lf 8560118005998136262698) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 9298140881439586730008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 909832137216704520) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130745) (lf 8117197971152999383048) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630585349) (lf 17249050849) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 8117414157133615890572) (lf 15033172003) (lf 8117477227315245695044) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 136351925076026) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 1004423673115541524) (lf 1925283) (lf 1925283))) (node (node (lf 2885902347) (lf 3260711) (lf 8707610881700160389140) (lf 2885902347)) (node (lf 10847144912192639614982) (lf 7895891089861657165840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174300683) (lf 8265105215404137693238) (lf 58829174300683) (lf 58829174300683)) (node (lf 109412288176133265261412394) (lf 1044957720505810986) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187977) (lf 3342675) (lf 7748461263454904713252) (lf 1187977)) (node (lf 32439284424723) (lf 136349643374616) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970752647314) (lf 1080987063388209228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952553) (lf 1004413780866187334) (lf 17248952553) (lf 17248952553))) (node (node (lf 101715094462613) (lf 1335363) (lf 7231952437086679138354) (lf 101715094462613)) (node (lf 16711622839) (lf 136349911810076) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 666609717040283660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 7231862342004387381256) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 8560090967907697573900) (lf 7231862348606289805445)) (node (lf 1564827) (lf 1135014320964337722) (lf 8707908146763358076998) (lf 1564827)) (node (lf 125357748953282) (lf 136352864600136) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906676933) (lf 1004410480049553444) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626565) (lf 3309875) (lf 6936804515414115024916) (lf 42332338626565)) (node (lf 1351817) (lf 131951059927056) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 900825483691229248) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 846777891391242296) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14161207443) (lf 3408225) (lf 8560181053094384680996) (lf 14161207443)) (node (lf 1548467) (lf 9297996766251510611992) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644179) (lf 10201096216) (lf 8560235103986494619698) (lf 3959644179)) (node (lf 67623924949035) (lf 7600959364060951412764) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 1004410478438940684) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180253) (lf 6936777487219280986120) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3326221) (lf 7748515293456293724172) (lf 13355901063)) (node (lf 6510092321) (lf 113262784528460) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 131955757547606) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 860285396503117862) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571798148) (lf 3506497) (lf 7453367392674450538516) (lf 85771571798148)) (node (lf 129205167055019) (lf 1116971880478769168) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 9298167925027583557696) (lf 16040714443) (lf 16040714443)) (node (lf 7449960527) (lf 882808887433527356) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876933) (lf 3178861) (lf 8117414160427787976742) (lf 10268876933)) (node (lf 65424633258023) (lf 927825091357147160) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839069209) (lf 1004384089891045384) (lf 5839069209) (lf 5839069209)) (node (lf 16712130791) (lf 1044957723861254236) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 8707755016679445807160) (lf 51129237069837)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1062954524816015372) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 7231970428395444469768) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1335431) (lf 8658067577) (lf 6051198665889813790732) (lf 1335431)) (node (lf 121506840682645) (lf 12482797626) (lf 8560199080687033729084) (lf 121506840682645)) (node (lf 516151) (lf 113261912113206) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004410478975811604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778629) (lf 3440927) (lf 6936714443421567451156) (lf 10268778629)) (node (lf 160531180961796) (lf 1117012567442522202) (lf 160531180961796) (lf 160531180961796)) (node (lf 15638012103) (lf 864791189114060854) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 860288695306485802) (lf 15638241481) (lf 15638241481))) (node (node (lf 1224988445433233416) (lf 3342667) (lf 7453250307880231714852) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 9297861658262689251352) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9298167929425630068808) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 1004418178778546244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7305793452179133595690) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 9150666008041444212760) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 945830694914506760) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315186360) (lf 6272559592575707807752) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2483200005) (lf 17249018049) (lf 8707601870102859120652) (lf 2483200005)) (node (lf 221199) (lf 16107462768) (lf 8560235113882099269700) (lf 221199)) (node (lf 565315) (lf 113262583201856) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1062954525352886292) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3244331) (lf 7231889370199221420052) (lf 10403029131)) (node (lf 12282290311) (lf 7084252365015470014480) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233316286277107722) (lf 8265006138411358617658) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 882803388063408178) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812111379) (lf 3342681) (lf 7231970443788607258660) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 8264925054926368129048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 679957) (lf 1135039055815114828) (lf 679957) (lf 679957)) (node (lf 7986896979) (lf 990900782491205702) (lf 7986896979) (lf 7986896979))) (node (node (lf 101715094446217) (lf 10939924496) (lf 7305793456577180106802) (lf 101715094446217)) (node (lf 16711688377) (lf 7084369465202851627036) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 8707601867903835865096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 7748461250260765179916) (lf 2617319431)) (node (lf 1826967) (lf 981890282822516800) (lf 8707908148962381332554) (lf 1826967)) (node (lf 125357547602052) (lf 14630469708) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 909817291058266148) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3211577) (lf 7748461254658811691028) (lf 81000833945388945089052676)) (node (lf 1908921) (lf 819734302119346192) (lf 1908921) (lf 1908921)) (node (lf 59929625468997) (lf 981890277923455040) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 1004410481391730744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 8560280132286187012132) (lf 7748434236364146507923)) (node (lf 1548473) (lf 7896071238244798824472) (lf 1548473) (lf 1548473)) (node (lf 999917328870719638) (lf 9150593986731289870426) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072819) (lf 1062960569982378058) (lf 2072819) (lf 2072819))) (node (node (lf 10537361547) (lf 878304192119652376) (lf 7748479288848530505784) (lf 10537361547)) (node (lf 103916399648939) (lf 9298059818845317169180) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 909832137485139980) (lf 8389369885) (lf 8389369885)) (node (lf 17249050845) (lf 7748434226463977652232) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13745036271623) (lf 3457297) (lf 7453376395475658784780) (lf 13745036271623)) (node (lf 15100813469) (lf 123158389325900) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 131956025983066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 882810541465698342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 3195205) (lf 8707745989688981749780) (lf 5301739535)) (node (lf 1053944579064422562) (lf 8265069165716397735952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 963880277192048712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 909832140706365500) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910035) (lf 3342701) (lf 8707745999584586399782) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 1116976278525280280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794649) (lf 860278797419986952) (lf 794649) (lf 794649)) (node (lf 16577880247) (lf 1062977068226936936) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 8117513249515194957880) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 9298275991627431346204) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778319) (lf 738671709124853780) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p39629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f2308c6010c2116de30185b68b67180c2d945b18c0616c22dac6030b6949ce2259272a72b11249ca539187724e429b0c44d26c14d2e14c934aa57b181495e52c9884e4b2294ac04f25294e6e029929091172654445489d913a091a46ec99511b94e6614281caa56f07ac95b539780da01e4256539580f219f4240539385361ecc3d6834c821f043c085802ca723109c3bd8191072514d62268534a71f09a41f9938d83a6081a44cc8fb11314e2e0ec87ab0a42166a9c4c7b307d14e1e17b83e888bb012422e53858b0a15f42b58b8ca7071bfc37e863ca703109c0c8838e932726544c9537fa0023e640fe8faea6fb4df49bf820104063e0a9bfcfad03fa3e5a9becfa51f1a07fc7ff45358eb214d29b9d373176d4dee302878108e2158a9bcc285038d14d60ae8534a6ef07542908598a6eb112c364863ca6e7311c1f98c36a6e3012c36d536f8c020a1441b861087d710941f5536d8492094c0e1536b850a18429b4c6b10166187c1788969118b23b4462445f80aa117a9b3d35f04f2094c118536582a614da9b1c34d005a0bd40f483eca6c3180c30285308cef19ec33b881a867f0a4c19f535f84f2070a9aec44d02a614d29adc7b307d54bc641a92f0a6b320e421e5357889a14d29aac66700c21a2c048935392e221a64a98868a55f108c14184110879231e95788c6a6a303f418843ed884a0fb29a7c4250f660fb29a6c1e104654d2e36480cd06054d262f5851ca68f190c34550958e161c1c31e508d852202cc1795089895a13ec2405079836206ac8115075a0ea422483c84d52129422683a908909a641f2844c4d920eb423484484df20e94d167e581ab21754d0e40487ff0f3d4d0641087c8a67f064c2b0524589b6135c922533d8492094c0e24965852202e4179490392a6240a444c24904a6072a39bc95311111ca639b8729103522fe26f84e11f3522d62118845051210f243fc8390fd91dc613a882d0bf21bd421080fd079e25544ac89ab1316226c46389a910fe262499d83110242048c38e871f05ca19a402f80b300621ac432082f3118622fc4a9899110aa259445a800f0c3e0adc0c38771048e1ff40e787a107d94cee37a842101fa0c3a99cc71d266f267c4d08984a66b17e4416860aa6671924358829101660a9c17892ab114d4cc6987883310354cbe22486070c0a1202996c0b905e123464cc88d0a65731843688c88839b18f43ad86e08393072412581cca653057429c4381883e0e02993c86311fd4be620d92f8a64b00dc22a5323889201cc0898480a643030c265531f83c6077c265531d9356231a98dc5f90c16081498cc95711232684448531785064c560c981caa6271c7c988d2af12514c3e3d787ad0c7903de360870e81e703cc00980f6a61b030c266530b8d8a133426480250f6a18f2984c23f02414c1e3d885e90fd94c160ea859ca6071bd438f53018186133a97fc64d0d7a1b9297ec5f904ee4be430592fb91ee256e4ae895aa5f309dc21952f7809622cc01652f583220a0c1d881caa5e71eac0ec83daa5e31bf440d42378c0610943de881a846b08d41248236854b191415252ef8cd6019c23452ed8502072a975d26f25d3023c973c8a910c7266c43152e5808a04bc07752e3826a03c2970c1f10b221efc2f952df8f66206a96ec97b11554b6e08b808ea5b3212c47e42a7851a00ec15352d78d5e1b5296ac04525a704b407852d18d621b52967c279038d4b3622a86d9258b24044bdc99112f522f696288bc90af240c42b92cb915e49ba964c785033a0e4a963c8a724dd245648a92c5933223f2961c1ff01c94b0648a8999114d0a8e01e82910c960a8a95fc1bb036a098a95ec785033a1582443c8ad1302221a437c915133221ba95dc7950f32206a22dc04f08b54ade3d885b28db7030407646d788964ada30ac6db0c2a1b5a95cc6af09b21b6295bc6c9019a133295ac36725670d8c86b52ad8f760fa2459c14f029a098a003c669000e1a2c95688b29177181c38684fe88b3111c22c485b90b622ea958c8b9121f254c48752af9356260a483c9991229212e4258906800f001c000866905694ab64cc896a9247262c49152ab933222f2954c65708bd4a9e4848916a54b064c13152a38d621abc8d052a18cce119a94fc02f12db197c94d484f909e25b246ac2c722f9214e42988d49213213c48449359232264449a529d888e117294dc44708bd4a2e01b8035006200bc9459037252640f294cc6d912ef24544cc8976a52f208438f52958ca24a4e22384a508b54a46223865b08bd247642b891ca5174a2c81b865120794a3e4cc88b291a7234c946c991117d4a2e329865f20f54a26092928792b24a164c5887e8dd7065c0cd802c8dcf1bac31186e6a50706640ca802ca503063c0c6802c90bf03f40914431883610c242ec6f5105a17ec07e82750c1625544ac885f10ba250443f89890b3a048426e871c863b0a5c18e82fca4ff15fc2be8567172149f629d854723d549ee1258253046549e693c91ed09ae47e293cc4db09c247a293bcb7f1a7215cc696527584f206440e5527383be078c2675271a4e247f427191e8a4e3137426b91f0a41b138c906526f851a0a8a936c07100ea098a935c3b503220722934c04f08bd442e29e85472215499e9329267006200d480f5267a4ca3e7401d8f82a4cb00cc01c803f1f09) (ReplayFast.packedGroup 6 0x166e0ea859a8c3f213c30f544b90ee2412a24c2f300be511e42a88c2a88b1a2ca21c84f11fd510640787eca87f013c954543d80921162a1dc67908fd50e60c881c6a86f078c2f38232a86b0cbc3735433a7f213c2a18c169040950be476859ca85b4ea497c542b88620824a14c89711ed509e07f8120a84b1b449fd542383ba077c016542183c608caa0fc74d26b95076942888c9257250c495541b93061c72a0cc3c71169505e4228610a69f07849a7485d83b21eac42e5415900220243f6541381ca1b6443b897ea82320dc3d987eca81f1df440d540d8962502e37d84f08ea71d4c40d54098df60c3aa03c68b280b213c4545403807a0392a00c7bb07d94ffe3d885e50fd94ff642492c6a7f703f437a92cca7830fe49e053f9a65a04829fbc0fd02414fd62ec93f39046182a9e9c3f927a54fc635f82fea54b181495253ef904a4fb621887cb27d725a447853e982e605b401653e78112048a97dc27725f54f2637a93c892f3213c4bc53e5809e11629e4c82f27914f8e11f93caa7c322c448253dfa6764f7698e8878a7b7096c0e153d98f5612c42ce53d7820613ca9ead2a102414f4e13485d925f54f463de85b6a74b1bcc9d253cf81fa4f2a9e6c04b01dd4f2e21893a902414f269d693770e394ede36888210bc207543d184b10f964edc2ce53c78f96226644c89a6a61708249858120a78b06441ca5309a61208229e1c65708ad4f064128430a77f078c2da53bd8de613c29ddc67d08fd4ee63d1859ca76f23b44d253b58c924ece9ce93b1a5ba1b629d7c1ed0f7a16d2390c169040d1c6e39087f10e354eb613493ab905e10c29d4c88111ed4e9e4188430a5f720c421892fb0c154e9607f84f0a7474a14091538b92ea1c7a9c3c0c301e94c6610493190c154dde47c898ea6d307543d185210b354d8e305935592b62632441c88312914d469508122a65b24a443c53258df60c4298dc12325421c7a985d28511294c164b48962a5fb096c0e552f180d201ac1315289a5124e7a975c24712c14b36090871d2543220c4c7524588da158a4aec7a312b926d607f81228ee310943b849b385364d8a4d8c29126d1073632a81cc935f10fc966485d8b7a21724d6c48f26a926ae135931a935300d497549a18bf64dda4cfc41b25f9266e2fd938a933310a49c3499589ba49124c8c7af25e1262e2109350931310fc99249818d6a4cb24aec5fb2609254e22092a0854b0a34152494788964c2a19dc29306750a7e146829e8867106c219430f88420c3a177c29105dd0bce14882f285e30a4417844c18886130247dc27310bd182e2fc860a88c711042314469888211a21c1c41f07050ade14782b6856b0a3c15a42b3851e0aca188c42106210c36210830c897b110c25e4385883e0e121bfc41f06fd0df620f837c85430a3415042ed85220bb21a0c29306810cf6149833c885f106c217442d883610b222ac43f08a91196220846488cf1104233446b888211aa295c4450a5516662fd85988b3b17ec2ce44f18bfe13c22cbc5fb0b2d221647d8884817723ec05d48f991f623e2441c8fb1105091e4ae8246912f257444b492592ba2492497c95d125d23b64ae894691032574440400f91da003a458c8ed116121de476887690d723b443548d991da236242ac95310a9253e4a9894e927b254c49e487592a621d24bac98b131124b64c5892c919b262c4664939932a24e2489c9951225052e4d0814a92d326844cf49439342250a490c9a11241238e4d088e2914726ac4514859935621624a0c9ab128124a64d5892891b726ac46d41db9302076a4a6c981129924ee4c0893a91d7260447548e19302238248cc991123123a64c888e890e7264443948df9336237a450c999114121264cc88488ffb26c43fe4967936a1ff24b1c9ad0ff925864d987fc914b26bc3fe48a393521ff235bc9750d6d187e4b1861e9143258430f489f92d2187a44dc9670c3d091e4518246911b22841234885914a091a436c89f048d216644d824683b722340ed414b910a052a05dc86d0175003e42c800e90ab2154007485190a2003a426c84d001d2126424800ea743014c94d43db883a0f6a1eec41d07b9167e2fd859e8b3717ec2cd45558bfa1552277c5ff09dd13ce2ff84f28977110c25d44bf888612fa25cc4430971442e2a5910aa553111c95452b78c064ada9c4c42527111176223845ca6b3108c9ac536b8c024daa934c44724d1117e223845ea67f181499f537585324dd29adc42526b54d962269364a55f0ef4957539f84ea4cd297cc83125f1259635a8964a63f112c98f532188964c82994c75926514c062259300a73b192415352f3883a4bca986c44b26194bbe22092ee88b7111c22d52ad884a4ab2190c429064113fe30384fe85fb0a6417e430185320c0217fc29905fd16be30185ae88af111c22b44d188961342265c44b0995132622584c88723109c1c84395884e0e521cbc427072d14c6226853087df10941f743e9884a0fa21f3c42507cd0b1614b82c486070a64181431d818a0c7229cc44d0a7114ce226853288ff112423f45658c0a15922b1c6050ac515863028560871f109c1c74393884e0e4a1a6c29b06990c1614c830489031124240447d889211f223cc44908f111ee224847a899b112c26644cf8896133a29bc44d0a6d1576302855c8abf18142af443d8846)) (q (ReplayFast.packedGroup 6 0x11fc1b283690c9e39e473d87390d520b843b18d7f262a124c0d88b7507ea2d4aa87c7390a25543632893a0aa1702d4a84c8af10ea0392a79c4f50dad3a1e7438e8b19f2380c29e8e99a73639fa743d4eb1c8a19143408cf91c06201c40a94f3274239fc021926f115e240c248845506ca1d343cf93650ed216843f28e8709aa3a62a7ec66708c553ce67c8e0329d63914322862526ba4d942d08e8729e639fc021926f115e240ca758e4500861914248845509aa195474c54f384ba205402984590936158a6dfc5a1260133e66df8cf8a9b701bc23f54c781721ad425f4dbfa9fa5424a758e45007e531c457873702d621a440388150a9614fc73f8e8b29fe196c3a68dbf03fa39ec1af87e90ed21e7ca798d7f29b6115aa84c54b035639fca438d7eaa0702d407254f18456105aa63d4eb297a391273bc72f0dcd3246253845c8c7f324467c8e771cf618fc742c22b084a108c73ac7e9082d33e62a48e908c7f39d473f8e771cf653ac722863f1d2e1914648803f24de22a4427835f0cb639e467c845d0f223a1273acdbf29e239d473b8e7b29d6391431f8e970c8a324401f926f115625ec4578875084a10a42118c0518520ba4a638e992a06138426b8e911d0e1faca83c6bd0caa1ba2a81d4eb1c8a18fc74b8645192200fc93788af10ea22ac4bd8e771cf653c473a8425084630a42148c0505d2531c74c94e503e21f9c20b54c7884a108c27186d9298e5392a78ce771cf653ac722863f1d2e1914648803f24de22ac4bd88af10ea1094214842327e20bfc17e8e990d5602bc27180e50db2531e0f894f09cef32440b0824f04ae108c1f88e771b7e08b40fe8ba69cef540ca638e76aa0b0f045a85503a9f23a2ca8194eb1c8a18fc74b83531cf20fc43228c91007e49bc457873729fa05841278257084e108c6df822d03fa2efc0b5839f29962f42a81cc910a8a39fca7fc65b24d1538e1fb8c289923380c1b28e790c7e3a5c3c894e2967b32441cf8b3ca9c7538c31f94caa9c7108c6234cf98c7e53ac171463f99f253ac722864b1cfe18fca62c4a508ad33e6a758e4519f200fc211926f115a23ac32794ff298a538c2008e7b082a2e9aa71d4eb1c8a00fc93788ab12f6538c73d81fd1b7e49a42a58e7ea9c71f9c3f48e991d22538c2ee86d8a9ff1efca62c64f29d6391467c803f24de22bc39b94fd0a9639fca62816b24d253faa80c74d0ed153160d5854b298a35faa7fc42303e210946df8cf903fa105c73d54fd8286050474594f91ced53ee3288456a9f3109421394f782ba1d641a654f58d7a1b82a79c4a508b953c63df841699f3380c1b48cf906b639daa71c6b129c639d2a73c97b0da533e61708cf891a7000c00282f311a60d0267cce7b298e35fc21284231b7e30a4a758e45006a39ec1e88e7529de045c67c93f11d3133e6a758e450c924e74a7188af115621d44bd8cf901ce0fdc36c4cf989c639fc32894e6994b33e41cf8ca4a9df10a421194ed8e720ccaa63c425084630a4a6c94c6a9d753ac1b58e02a9d753aca6c8e7505aa39e412e8425049e05841ac83671cee39ec1e882d71afe070c0d48b24a9b3109421494d8a9d70d9c6df82d51cf210941278257084e108c73d836b1c0608b40fe8ba3174a2e9c1ce83f526e653a63b18bb8984b311c1cd8c24a7e3109421493f0a9cf138c9d08e7ea9cb02cc07254e3884a10a435586af060a033474354e187a2537e358908ca9bb21cc4554e8589061a2c3338e84a9b7120c04880611d0b126c74254d981820bf2a6bc48f0cce018423454d58156072aa69c4870cce4d1aa68c42908460ccaa67c67108fd5336170879ea997201c40a879ea99304dc05654c787a239d2a62ce7f095312a4328845ca9871d349b254c18dea1c72a5fc41d0f4a228a46dc8db11dd4f2e417827327951d4e3ab87528f971e943e554bd807e0a7aa5dc0d904ce0822a5cc28503261844a5bc8010ac551563409455095952d635f86e0a967040ca0554b183260712a57c091295b4b9c93754ab83da1ef42d94105820a041c01654a9907a52929d4d3a90865529e0e987a507b5529613f8610a94724c447c81b125f1528613a9426a78f17841fb93c6a93f4a0c016834507255276379871ca93725d444a52f781820a6497b54998ede0e7c3c9532ba6563212a4bc39f03060e0e3b78382a92b321c629858d1665524e2be857b16e552460ce85648b7f16fc58f525d83ba08b291bd075132a48dc271925ca91f162c93b548d82b6055c131548b8da2323aa44cb390da22cd2589d4890baa176458954899702175c58f5487894e50f2a42c1e1081208b29f6c8250f4617249f65483884a0784131548183c20fb2a3fc27d28fb0eec9ac547b85720c82a3cc0c128f15116a228454a8f31afc180534f881a4d3a9d3c277274d51de0f0935aa8eb09cc99d882f263a23bc219547384ce208406c9424a837228ca0d530984ce220444b9308a7eb03649fa547181fe4fd613393f528df4a1c090541da83a0482a36c04501d951ae02f82b6a8d31b1c181546784d64fd2a32c7a30f955146a288206a8c7011c0565461832a0e3aa2fc92d12b151760ce8562a8b7064c2b14939889a112c2d8455592721552a2cc8851261515e0c5877325d5515603e8122a8a74cb40915451912e239a9e3c1d30f4a4f1c104544f91321f22a26c1932489) (q (ReplayFast.packedGroup 6 0x388632a87690c661b82175c63f08be02ec3678e99008649bc45788ad120623ac22a8f4b27e23aac1758e2106b60da435b8ec71df63cfc1e885dd0bb60ffa175c6550a8a153479c8f3f0e9a0baaa9ec4b510a954be310862b0dc93d2e31f845f0d9e02ec333804324de22bc481845510d2229c4258f4b059e54baa9cc425084e05441a6552f8d6e368c2708e871ad93d2e030952e8f535304463898a81771b3c72980bb0d6e151c73346f78d7a4c3235bc6550fca1da425bc6330dd10f4e32a82eb8fca1da205dc3c30f123a6472c8e6d0d9a39343ae8f4b090e199c21f803700c226b4a6981a912d625c46fe884b11a221a4481835b06d2119c234808f08aa392c72780ff0a9e0a4c9ae8e610e8e0524450834110921bdc17584b70f520f4c06a80bb0d6d37660218dd924dd54de0308090aa6b00fc0d494ae9bb322a442794d28d9f10942138dd92a7e54dcaa186cf003a3db63a7834c8d9f550c74c8425084e10a4162862d069a05443678f0f1ca6386c1a982a1007e3b6c4578869059e363403081a901211b3e212842708520b14316834d02a253e474c8f6d0d9e3ce42a28e209edb3db42a28e3e8d9f10942138429058a18b41a681510046198431594f90d9e39842a28dfc8d9f10fc1468043054a229c45788a912a6212c481884f2a721154344953d0d9e1334a9a88a109da148c23155439d323b047638e4b1da6010c1528953059e360aa9bce992a6354dc787848f2a6154de74c8487092a54daa9fcf271da23d9ea7c835b1ece151471c4dd99d3237647938f451cda3dfc02182cf1b521224a9f8df109c6550aa9fce991e8a1224021953f1eb21354aa1c857131155060608304aa7f3a647a2848900c2010c21384292a8249bc00888a7058a212ca9f554181863a647a2848900c2010c166926f1dde22bc4348903011e02444c481170352137c0778e39044e3dcaa9fc62b0cc24c34a91c4ed08cd39fe05980e09bb33764a918e7f2a630b3c6c64e7f9cfe0b3c6d74e7faa7254f4a948e7f0d6254c273fd5392a7a39fc39e87472a6954f61678d96aa6b010c74c842708520b3c6c98d9d090e49bc457890308aa137c2718da32a6a35b273fc043087e54ec1498e7f113d54ee74c84270852198433382c500da364aa9cc4d500863a6493788af120611542439537859e364aa98c2cf1b01548e6ec8f4b859e35e26ecce992a463c3c72c8dd91e9539fe45882a49bb312540218e990852108c93788af115221a4481884f1312138c6ec95310e2239faa98c42708521a243478661058a01642c28090aa4754947298e712a4654c472e5523806e199c247806109aa115447e890511fe212c4359522aa6300dc333848f00c2110414995291c8e1ac4a98897111361a2c39e87471cc254dc22a88fd120a212c43584690af20242a9bc4270852137c2718e671b7654d62d080c30a6e133c00e95338c560b12a98c0370cce123c030890f10d254be234856d0121254e01b848f115e240c4c484e309aa254aa92c667091e018401a95250549254e333848f00c2229c45788a9109621a442789530122023c344826d01fe1c4ca19552d806a54ae45382a4aa53109421495278d9203341825525914e22bc454884b10d2548e4278469012215e4345445f8cb6117aa90c01108b1547ea028688aa3b1ac4450551b891a199c34589732a3322c4a47c035054949de93b8d2b291e2de2a8bcb7f19cb339465755158ad626b2a89c015253549de2a792770ae215e45be55118c561332672c39b073e3392a03c2c500224a6a22fc45f0c7d4ff6322940705493cce97380909d9b17fc08182469d9324244264ab195620e745594eb189da045c388851688bf3a6412e8425084e2054214845f2536115c0088013002a00bc0298049009e0b14315862d0cc21a5c1828ec9099a13b42b193571d6236d429f8de49d63205412e856326ae1094213834d1e6611047588e391ae637f47038e0d1c5a1914030828d016605249fe4eb188824d5c75880b31d9a54446bc4eb1a6ae14fc75855118882120c059829f1d9a229c6ce884b0aa2118a799ce210a7e3ce2764c425084e0d3412e88152a223b2422180b52a263ccc7668f451d563964763864505221ad49378563114e4d5c45087471e713cce2218425084e0d3412e88151af236046d48d83051a1ad4322856324de4d5c4538f331b39544e2218425084e0d3412e88151c7237f47038e0d0c8a0a3435a856324de4d5c4538e2d1e671d1c4504ecd80c21094213834d09063b347238e4b0522050442481ab10c20242766c061084a109c1a6828d1e66212c4248469028605042a793571d993cce45394bc9d93389c7998ead1b2e39747648441052202cc030814129d652f2a88cdf11b6a37646e48ddf1ada36ec6e284410526050403080b9054a53ae42a88ae9d33109c2148e978cfa01e41624e038c56006c1624cf98d7a4c0231fccf91c0618fc74c4e91815a3a2e00d80ee9d0f10a421187331cff04d4199463f8c7e151c7484e79916249ba722c8b1054135fea1482068c7f33e47018e871d2e543473f863f19f2380c12e88150ac614f4a0f8e8a8c7f53ac7228cf91c063a1c74b950d1cfe010c325926f115e21a431f805900de35fca758e45008633e4701849306ca39e473dc1b1012118fe7438e97093e19c467c8e032a1a39fc31f8425049e) (ReplayFast.packedGroup 6 0xa64a9d8907251e01b4407880704ae20546e683711c660cfc30e861b0e7a1d1c15b8de5001211349b285910b6a12fc26a8df70caa1afc3f283d30c7a1b84348879e9c670a64036800d0016052415b8de50c321984334844d0e9a4d946f885910c9e12fc31e84d50d7e37da716c3d112ca377c2a3853d1bd63794713c74d0f8716849b24305867a0cec30e800d05e5076e0ed83050f8536d646888a68f87374c70d8425084615243e18f20860b076c6da83049c3313546fb4e0da78221644774db58a8e152c7428e329acf09a4a154961826a03ca3e1c22b1ce91d1639792fe87f7192c021926e83b7076c77a854b1c31076e0ed8dd3060b152c6da42b180da0a3c212842905620abc44f88490d5602bc18241db9c963b941fd81da83f70dc41d141db9c3600fc7608d6b06da359c7068f2d0c9249bc45388af115a22ac95588d10e6e25ec3a288eb07320504036841907a21ac40fd834106760bbc17987c30f821d041ba830b061202dc4b09505048e09940ed4e0d828200fc036828f084a109c21495411d4a0f44a838a1f182e300c78a82af0172511c4b24d679c36109412782570f7e359c79695410fca3a94790823107a208045d24d67807e35ac324926f114e22b445592ab11a223ac4bd81fb0e8b5364752459f835602420fdc14100da10641e886b105de0bcc1a083fd07fe0cec369830b061202dc3a08745105e07ec1ba92ea87f70fec2a58e0c87f7010c325926f115625ec45688eb114e234495588b10a9655c41e883fb05de0bb430e800d06810fee1e8843f1d0e38fc35883fb05e6003419d43fb80da0ac41bb837506120c2c1e88d67051e106435882f3113e02dc3a283fb0da60ff41ff882f04d24baa1fdc3d12ae6167c1fd4c318d7a1ba22cfc82500da0ac41bb830b07a225947138d67051e109420c86b10f8a1f04179889f1c66258405b874711da38b42cf85a1186155ce212842307f230a20edc3d111d60fec1378825086623dc47782471146051405b87a303b55416212842302d60fe4a825571a9b2381a4cbc8f9132d392e7728e531c96152c6fe83651c9955be4158432a9e30fe461c4e4b9b7653c4725806d06e210942138e4f29b2391cab6c3d1182d53c61b494f0aad7188c3198768a9e30e646fe854d1cce53c4ab4c7e906d953c61cc8425084653c41b655678c360cfa772c425084e3b941ac8dbb0e9e0d34ab2c01500464b8aaafc49f0d5153be94782b49dcb53e4772864b1e360d6c29f8e1a9dcb53e41ad94ef1dca557c6f285451b69558e00d80f09d2301147485561802a008c077555f884a109c3a7834d2abb008c00a80f09dcb0d6c77281351b693b96036955d022e53bc0218ee529f249bc45788692ab6557c2a2812d1b39557e0368043022e49bc45788692ab637c41708d6caabb04d41a98dcca9df0d6c7728f271ba6386ca778117007e01b41a98edb24de22bc434955b025a3632aadc05f0352022a59dc39d07422cea25bc625096d556636892ccaaaf01b415682e2aaab1ce435452d380be0242772c35b053a10942138ee51b6a1d3c1a6801500460d4caaa92d31ae5555603686812aa30ab403e82e29dcb5544a7c8ee50a8a379279cc015003a5322772c06d29f2151479c801500460d4c77292d31b3a017c24a9534aaa30a846e98429084622bc4548737109e55446c695570e225552aabd4f91e3601b43348425084e1a24241835b0e9e386c1a6803f004600740a18045025a02b40d0816b03e251b2aaac12d0665550621284290d7e5502aa8c07d2aa1554e09a94d0aaa31a0414e806d055a0d4c171554f8b2612fa96ed2dd0da9553624795369cf31b5473c897eaa97023c9a98688aa931e4434555478d621abc75a95291eb155161e888d2aa8725ac344553faa7e00dc0188dd2aa7f363401e8d6caa773714a948ddeaa67199c3445531a54e12f2a5ed2e729794f863a693569ee70e6c562463fa4de4f8422a406d8c7e0b440364cd9808600dc6bc4c9d993a0e7c66c4f458c660c1279cc425084e3db277dc1410286398672594f91cc13b1e05980b51d4a54a478a406d8c7e0b1c0364e99806e241447f886b109e02441cf93469c0721ac04846cf873e0e8460c46b78c561ba222fc2ff1c060bf2175c8692a6d01b622f806d017702ec32286431ca502ee793864b1cd901b622f863f0d9e02ec0368f270d6e0baa6ecc8dd10d91ade166863e85d73bbc0218e991e8a49bc45388af2556240c1678da900c21224a9a84551c720bac32a876306b60da47688f0727e21ba475a86bd07a225947ac42eb85d61adc7b942eb89c23a1c6f8406d8c7e117c05d86cf1d32109c21482eb0f1219543b18dd91e1e3ce4763848f0c56363403682c49bb3010c9378dd91152213ca9884951df61a3aa98ce99084e10a4a9d8d930d0e01b438882c51e9718ac3704f3f892a4d1a763ce991e1e199c76386e111521c44427868685d718fc22f8e992a620baa79cc63f1d32117c78786671d8e22a442786891df71c443734ec7884e10a493780351b1a1ba4036953285d718fc22f80bb05d63916722897285d718fc22f8e9905d63c3c33386890c7e117c05d86cf0caa1c44710875f0fca1b9474c8f0f08820a34407842504ae109c214862b0d7a1afc1628f150b6a3a9402c801d00da02e429b834d1b1a0a8478d8ec1006a229c755c1491091)))) (q (q (ReplayFast.packedGroup 6 0x4b1c35888a10e8e0d6c7624ea386c2572c6be8e091d7a3aa41b48ea32b963bcc5d595c304063aca779c6010c0613942f78eb29d5307c401d95cd10ea572c301860709961324057862301ca4e842718ea89b5b0ccc16683209afb56641b045938c02180c77943618b26180cad486012b9e0d846d684dd1afa02d435780a70c8257443df86d912fa21d407295d583e217baae8d5c10b2536b6ae2959d1ea214f46d68f18a53f12544c44ef3920a240443b897b01ca1b645cbc1f1172d35f601d8031007a3bcc72b94871af93bce94f95d086c33d8405a84432b3a3dc40538ef306c20d447398ed5051a00ec7958149114e57544244e9b9e9a4e5474d55d585ba0b346d9805f1d353bceace8f71014e18143038ef306d60d6c7398ed5051a00ec79581490e8e229c42488d1067e0dc474d93951e9a01841678db2ab8b08a430086032b893a6624a8e98aba719a434455d185ae3642ae7d5b50b25571e1b88e82ab7f135cadbc49108a9512ea2584549eb718043018f5b1b5956ce24794871aed56a6ad48592ab5f18143038483092a11ec0378d76ab53094412c80d12b8608b430086031eb5567e30286070cd2199c70293951c495166a2c84f0a827181430386690cce3a0c9ca8f129eef045c38885189e933a549ca8f428b273d249cd8f770b263c9426b95a11eca18143018c5f0a4231722c9cf770a8e164a7c0c6010c06171c2e98d308b27136cad086031e3e164c62f4f77ab423d447ab85411e313dae18982c49e9338dcad0853b1c613cae32282a69c7b0f444b24dada9fe180412882590c064e6cacf40a79e923cac053939b1c79029e7a48f2b0cb636b40534f5b8fd217b27a4d5a12b6539be033866b08cd36b664881ab1b5937d609a85148b7f14541978512814f029c79585bf1eee3dac2df8f77014e3cacace854d1c7916fe0538f2b0c02180c2f785bf1bea089cad445bf8c0618042f785ed1f02029c79586471cde3d6c35786cd016a00f4a0940a7ab5e196c2df80a704be09442a88f49093a071402995be893b1814303849c8d6f188435b4f81ab5e3e04ada853b1eed3dae2a08f6a893b01bc24e847aab6b1f94ae04f098cae4e8275bc435082d14e630286030c0e132c26480230c6614e2737c6050c0639bc7b586071d6e134401185329d6f39bc7b5863326c139be30186071cde4c846fa4e6fab8e38f41b595cb1d6e02ccacc8f810d6218043018e6f0c9200ecada8f092b9e17bca09c7bf1f0207c4adb9412ab9f5704784cf091f020344406880504a209647bb87ed04661f141018bb8ab6b571c71e95991f02180430195b509ca3ddc11485eeab6b00ecacc8f810c92572c75b80b32b6a07c496580e4ab6b56647c095cb1d6e56d443a95cd915e4e72ae5c6030c0e572606686c909a156d601d80a70c02181c73f81172b923cac28a849b2b69572630086030a8257147bb55c78a8a56f479555c58fd217c2ae1c6010c0617ba5cbc7bf0be116fe5cb87bf0b7e570630086030bd956fe24d929c972f2e5c05386032b6e2dec29095aeab6f3e04adb8f2b2b7a3d6c26e94ff1be956f63018607099613240098623253556deadb84d51eb52e5e30186072b323d6cade8b97171212c45c055bd8fca16fa994c6050c064ca2addc6050c06181c23c847b0c56006c2684b9d87260e541a382c10c7916fe7bb86010c0656ecade85bf173a2e542ec8b96973b17042e68b9cab7b1d7c9b095bcab773ddc12882592b7608c4ace95bd8a763daaaddc6010c061054add8b950ba22e5aaddc6010b7617145ce55b58aa23d22a04c103281156c61359355a6aa182aad4d5b11c79029e053832f2b5256d4ad486070c0202ac28a55b9844e03caadbc6030c0e4c84acc8df509c63e02053c6010c0e1464ad486010c0e144c05395b584be09440e2939b1e565674ad9c53d1ed556c62a295afab423daaad6c82f0de609ccad5d38b08654d569aa871eab531814597538ba71623d2ad3d4ad0129568ead195a58a7a56746f455a38a9636e26e5c6050c0604ec0a181411bd2372c3ac8538ab3b1814301959cab431d349b0559f845a17baacec1530a654ca62269328ab3737749ca8dc2ab33180c30395978d7a1322acac06f08f550ae41b85eb29494f8e2f080d904ce20841fc93e32855564e3de81ed07d92d461fc83f716a14eee03c93baab23102c9ad45bf963216fc58d558f90761e7a96fc83525bd5636a218688ab1712443219548856b019c15a554f816a136caa755898ce211f2965c87525950f7e1ef934aab0f1ec42d755858d7e1ba2ac1c6bf0dc9560639986e4aaff1af4266557d8d92133aabdc8b127393ac635784dd1e423ac4abb557989da3c82abbc0b509ba0382abac5ed03c617d2ab9c5ed0bea55c60f185b69d633ac436a5541879e0d32a9dc66900be0ad2790c0b50d5e3c82a82c667091e018423344bd8d5e12f2a48c66928d5511e333848f0d154a66284847c9e43137425e4e87890a3a1627184549ceb1e14a484e4b8c46188427a847d1c67006c2664e2d816a1abc26e9299097923a693783ff11d222aa6dac03b006a3e3a469c149068236d4937430591a6185c15088a72556234418248d3867a234c42988ad053d379601f83d102820bcc46092ab10a6229c1a0861724dd373e6e48de506d2373a6f2c3650086192c93788a7255623447168dc52a52) (q (ReplayFast.packedGroup 6 0x209475145398c8614e2469c74711a5373e7728dcea79f00f4adf4e87807a3a1a4a9c64712a51ea637a87a8a70b09cc9e74b9ba70a2e6a963c275258d392632a8e48a5bf109496f55af8cd2562a766c4211d995036081940ca7b307649ec53f784e64fda9b4c5c726d126862e389a0ab4b192cad254138332504a7c0c5dd1f0136d60218db4a94f0fdca53547f881e51fa9e0c269278150de13f9436ab530a1498a49998f7626624c0c29113014abe41c92aeab4b010c22a529f8c864a7aad1c0b32b3f1ac4178559b8b42133aa2ec78528b954ae336866f1035517e3b7838089e7182ca2f84f2aa3b008c00a8133044203baa89c1e30b6552b603b847aa8cb094c125822ea88719d423e542f90322044302819b0ac6505e0398262a8270afc1ca44ef81fe13baa05c57b0afe2dd2083c27b020e098a182c06d1dde3ad476883d106e20c129f6d4ad0115373e6e78dd2a4ff181c084826293db0a5c224867d261d27ae4f589ed0c79355e134827304de2ab25cdd27f173649fc2b68d56a68f1b2406685e9099d4cbe382863ca58f03f4a37939e933f20c44cf528981fe1bcc2794f778512505a76ac74f0ed13af606585a9099d3aa606083029d4717243d1946527da269411c942e9d3709f421e4e65878a071a700c53f1c0138961ce839b1735364629986252a252c5e42588a109665412268cd912b4238942688f5b1ec9134671284d1091639946c88e110d02154432d825f0c0a094412c8f5b27360d8c1178ea31d3632440e28da703562c5a751c36304be18141288c91038a369c0d58b789d3737bc01c80d91d3632446d34e9b80c206ac234889b011938962688e651b221804302825104b2180c2dc8e250aa24e6c1178e9b1d4634ac2e58d529d47181430185d70b8234a274dc6010c0a180c5f18bf10b7a2fca712ce652b421a047128de89ccb53fc6c8c6811b420d8c0318d912b4a1a046d083632b3a364434083630c02180c7048e649d2b15fc2b68d129ccb14f42a38f649caf0b3c2564d1d9a2a159c68e4dc38762071a6c8cda109a21a0416483631cae567478f85510c8a13442458dc308c218043028681059e364425680351a2615fc2be89ac9b873a6c7418e651b863a8c2a38e949d471a0430086030bde089c6d083629d373994a7f8dc29ccb1a04712c0631b4314fc6d08e01ab42152c78f4da18cb6324426886050c0625b49348da12a2614ca6d0ce010a7e3682700c16124ce380429f8e649c0301842478e110c8a06aca9b89ad10c2212c2b584689b73243c457496d80aa25b2268ce250d02018c6dc83630c02181430186072b3a380474d939509a23c4c2a08e091e85134634084d09d371a041b1959d1c02018c6dc86010c0653fc74185411c123a52712c53f1c493a3ea8f926e9c931f9c3714e438942227a715c03f24dd3896ad08e009c23199c33495a11c22380429e94129c23199c33486812b42380429f806329fe36e2704c2270bdd3816ace83629c0318143038e8f272a3cf26dcc6050c0e566a6bbd28f10c135960608300935f018c26885278c3e149a44fc6050c0e565244dc86b1221215e01a805f295d149ead18dd689a34e6c1b1c2c900c6029c6dc8e0106c6390c32284d1287e387c02188570a4d187e30086070e6635f2293c60319f238ac22a84d32b6a38da268c4831d7a387c32b845a86530ca40784363859238040318db9014e13441b185270c8a180c3038043054a22bc481845509aa4c8471544d18a4e1914311865b09a2387c715804309aa18fa293cebd0a4e196c70f44d18c06181c06184d08a4f120c75e845b1c3d0d8e9348e1e859335940538527135e187c72194ff1c3e3af432195a11c62567c3018607264238ac35784d5088a0d641b18e111c2e0a4c3a38149113e226c46c8903067e26241b88d770592381230fd4ff1c3e3af432195a11c62111432e959f0fca0d6437386e91c221c4435582930e8e187c3444d7d826a14626b2c527135e089cae149af80c60dac6dc474384ea4a2239fc2910c8254722c9c3250db5149e031825104b20dac6dc8367046225821b0c7330dcd018e1b0959906c2029c29380630e7e572c70486412b7a387c01e84e31d7a164c22a473f80c60d8471b873f2b7a387a39fd5a10a8238c2031c52700c60d84053836b0e7e39ac3a195bd1cad1d0eace85411cc91cfeae58e490d621904ade8e57007a138c24889af0f7e57022c9c6b10166138c01e85928bef510c9a3453989225112293ce4300c60dac739406386c2029c6be80631c8614e4293959d1ee114e630286070cd2199c74d45278c06181c14686450a72149c35584c88a7300eca954527888a22843a3835b1da9018e7518361014e3aa429c806309063af4add8e1f2b663892031c6070c0a12bc6b2959f1c62149c70293951c4a02cc01d85f7088a1ac4322828d24de229c45492ab1096228442782f10e861cfc34487130e2a1ff4466892d062252cc03184668a4f111435880b30076191414686050bee180c303926f114e22a495588a1109e0bc43a1873f0d120c2418587150ffa24b4a058c6b0a4e31a2779c05f135114e629c83609d7b56bc2438e249d533a8c1b0803b014e191430186070a72132c264801b0c56188c9978ea924de1ac43008607115e22ac43a897b1cfe3ddc36a4ea989c64e8401d8645051a3c4ca098f1f0882) (ReplayFast.packedGroup 6 0x581640c88172c0957b6af68b28a92b192cafc5493a9265252b7cc82f08655bde26b96f58c9618fab79c57d16c12d261ce83a116910dfe3b7837eade324844c256ef8912420a66ac40b19aa5bbc14d932eaddf102c1a58cd4a8630994a1856ed865e1ae43b386e4ac0358045d956eb8356435ab74c66927f95a069bb93aaac030fcc6194b9d87525a045ce4cd5a71258049ad4cd387525ab265cc82f0e392ff6224844709592f16b69826f04d22c6a5e1cbc307ea0fe45e24bc399a60fcc5fe4b1d97860e6c58e4bff9c4a32e25e3cbff07ea0fe45e34bff97fe0fcc66a56db90225b6ab73c5d50c154d362dc934ca633094c12d80cf250148de36084f7099141d613a9318932b41d491b899509ca138491d531981b2175c98c56e580ce0ada390c5df0e415b8e1258610adc3179c9df4abf84de099455f56df92d21f1a4bcc9790da54a1e943860aadab057429b56ab83225b52b0bc17526bd2b9e1a196ab07d52b86033961695bb01140564ab195c22ac41d0839f15b92b865738abb07362b82279c82309e55b7623b807aadb713eca2d564790162044b234b0d96220e7458656d9905e10ba67bc6310c6e1c3a65fcbcf197e0fdc67b4cf382a605ea1bec18306f932ee26b90fe96c720a44158cf2969f2d3c1ce8b62994b32ec65256d78c9254d2b6ac0752d655b4e13b826b04e22c42a4fd413293d5b46b688491092e3fdab68d21109264002b67cb6d0ad62dca5c8c5830b0215a45c8567f8c9e59fab66c67508f15b2e1438610ad8b1884b624ca7830a060c6535657acc6595ab64cb6104ca2f3a844d0890cea12b2b63c8191016205c401952b2cfe5b16311870ead8718ec9ab4ccf83aa074c66756c18c8e5772b44c62f2d115ace40c880b102e200cb5956bf8d8213329f5c26927d55af605f80bd04c55aee039847cad73105c1b656b78d860c02b5ac0c904c55ace33b82c4ad63142c37f870110220f04b3756af84f205d41e093670462027c04c81dd03be00b414a829b06d95ab61a195912d57094c1c956a98022006c07a56a7809603d4b52c02302f55a8e00d847c872f05f41cb56a18d860bfab4fc06b033d576e204834b2bb55a762bf857b16515a6e5138a250c795a66a069697925e23dab4ac01f08f95a4e1e081c8ad2303f4605568f8c5a18cc387568d8bfe4f643d58942ad1730fc61e84b1188158060f4830090db58044365687ad0e0e5ab21c5df2c855956b2a8b370afe321ab44c6350e1d5a1e12983eead0b1ae4371568383c210241a183eaad030a5c14d8390a6d352fc3d283f7133a1f224b1c5fd26d21e8c4a1c94312c551462ef94a707ee074ca28567f8cda1aa2b3ec6b90dc94ba601a92e9291d4cbe384932eacf70d2c1f55679976a0fe464655d78ad22cba910d2212bae484ab3bd10f0a7a43fa613c39b184d59d6b2e9673989e15ac62b53eb8bba209c36883f90f9e4fac2175671ace2315c2c18b36ace316142c08b28acdf516cad995a8868f0ea415c8346acdb0ae41db9610acd7012c0bd5669879a200c4089660868f0d1c1c856678ac215740cd847caccb30ec1cd8c1aacc71134224855c984b1b3c61256618d4e1e7a4ecc9d513b218f251eca39147a18f2b2fd65f190e15bc63c565f8b0e15d463a565d8ad2160463c565ba2ae12248a956598bae182ab2bc6eb0ac559562c2857d1665594e0f1822eaca309ac55f564f8b9e1744633562d8ac658b42ae564d818a0c02b25c58d1a7159269ec892b92565032b23c5b704a61592b22c7a303aa590e3e48899040d59061fc8bb2841705a4105563f8bd24efab1ec0d9175158ee011801d022958e6a068c50ac6f0d0c9645635833a0e5ab19c5e7203558c603094d71136023ab17d5f5056932ee1d0839b197549fe13d927eac5b065c29b562b8306517ab14c08f10c62132b13c5e50b69589624a848f2299588e33393fcac4322cc0cf561f806a569ab0ed27120ca416c26a905cac37407480a84dd1f31586660283a11641585e335846aac2b07b40f28536ac2700d4a47848f00c24ba2b08c19d072953bea7788a6ac1f0074056560d806a00ec7cd560ba12e3e6c2479084ac134074923848924ad18fe021863ea9cf539c4555287a50e047215ac66b0569581e92f909709ae491ab02d48d0a6d580e01d92cb1cfd038e01d92cb01c54b069609013090a403a960c493091a48ca106d2c1097d082e10582390419580646e945eabff000422a515da2aa40fc26b915c97332e645cf857f1ac157f65b2857f19e957ee0f683eeabf3017caee5497905609bca4b4b998b0a15f45cc54938afe524a745c0111d1557de26a8988abeb22e448792eeabe713547dd55f1abe23edc2428fb8abe31234249914cabdf137427855c180265702af6cc57074230eaa4bd49711b610baaf5c39d164557a64258468abcf00cc7db55e58da23122af1c22b01e5578624784952465577e9a9808e81cf0ae41ca40e381ce000c07155dd806e5772251c4a300de5622aeec08f264f4c9c4c455db83c20faaaecc0af01c1264e4c98986a29f0f448ed506ba0d613548335039a072453c26e9036a073138c26a9038abaf135c83855d1818203c2ae7cc672b9b30b41fa8c3cab83006c05655bf806e125402f953b1aee023aaddc27b045956d627b930cab6701bc23e558dab1a11529f6c1dd02bd3b9601a93ec9d47))) (q (ReplayFast.packedGroup 6 0x1954bcd57abaed21d343a4825d0ac1079e0f3802ca8530f140e4442fa85210baba8d7510c795ea60238cf28acb096c2b257a784aa16da9e8c1ed27a15e963da87b90c795e8e00b802902f55a9600996a4af431b44797579f8cde1df431e579d865e03ca001c5ff0bf6000a49fc8b1127d5e6e35e863caf3300f4bbe891508a95e5e2ff85fb01721ad426057958bfe17ec2fe85f91aa611b46a55793859e3a02bc8c2d71ca95e3e00e817aaf1b1ac49d8578b9b7253f2bc4c0c32f0f012c07844bb818603c2001c90b1096246447e84bb00061152bbec5ff0bf65df2bc2c22727995e0e1708d8eaf03030c016577f9096119225cc5ff0bf61abc25c54fd8bfe17f4a7e577d816a12eabbdc15300595de642594d6aeef018423240b7a55602dc17981d710915dd63a3833ea5db1e4424b868e8a67169429b85330efa516a04bc09725d95dce35784beae6700c40475519aa32244274cc66900be23f474c928f28d521b60819732827f04fc09e814110d95dc63ad8761265d5dbe213877b103555f6066957caedb01e4bb746998d321a4431e565b802e0094078526da4da0b128cfd19f2346123c7e6411d8366090c08e5625aeda5894b2d576f8cfa11f2bb6cfbd1f6e121c7dc576b8f02158aa34c3e328d158be2a8962e9fb73f6c2428fd88eab1d543a8881a956b09941338ab4aed31d2c3a4881aaecf05c40bc810ea64b040c99257658c9a1aa2bb1c89111e210b2bb0c7770eea18f2bafc83f077e5d5a9d4c27327514c6e13980ff105e1bcc98d43b987724f12baec5b9133d5d6e350958eaeb355dc4378f20a7534ea40915757881e3a6abaac7b10f5a20243b0962d08e24c3aba9c4c509fd5d4601284ceae9f156403b847e812b1de42b14093812a0004049574d88125202ba5c65125395d1e31586332e8d5d2631086252cce58b4ba3c537003a11f2ba2c4792d9a5d0e33c881aae8354ac354573fa67a08ba32fc65f25395cf641e8610ae770a5c1905739a6960c82464c2cd11915cde139970cae6b01cc23d5275876a49d2463c27308610c4637a871d118e0c42712c8271c495cce37d94b32e3e0c42b98d3a902415cbe0c881c2910f00fc937888702d55cb63a68530ae5718b435456958c625a52b94c6f32e195c9e5128a2700593d2e3108f4aae4b014c22c57238d8a1322471c3bb1169232616781c287bb1a7434a930e8473232498e88e311de0f7411c93aaae435024a59971f925e233a268c4d1014d5c16146805f29d753ac14f55b1905a56c238bc4b10de6208436885c90f461c5c4c688ed125e1674b81c23f09e156ee0a18141238532feaba95bb0be932f65e68cbd07ee33b25e1cbc3197d4f3e32193ceaab700ccaad4e878c8e3a1ab7fc7252e095bee3259702acdb089cb7f4b1d8f662c7255fc26d157d2d8e4138b62ac4f1ec4b1343478efe0d1ab1fc77b2cd958ae1cf962aa7af1bec9eb55db8f6e576ab08c7b12c7d56d63c29610a8ef1b04ada440d881a51daa2cc5ff28b13476b7d8d1ca88713eca21571d8aba1684b1656fb8afa5beab8dc5670afe2cba54bca970a422a72b8cc6c109915c5e61e96cf17555c560379442ae2711b4a2e445d8cae1172b88c0671d914d8e41693630e395c1eb8396f8abaf160caeb570f9876267c6295601ac02310ab86d70727555c2e7c5849520b55c267c884871f315c1e9bb8cb8a56f4adcabf57058cae59f2973d2e7053d5c0e323864322c55c0632286490c96491ab7fc04b19e55bf60f69590adf715ac68956ed8c8a3bcab6ac05f1dc95b0e3b3875f270533561f98cd4a6ab20b49aa542f88f2510c5ff96c30b4a50ba5a5c39d16955b2694081caad87510c5ff801d0a6d5aae030805f208d5a26030805f23054eb63ac96d4a71700fc7d350898c9249ba68ac64b2c05341e5b485851a0d33deb7e8c3a978b2f14b644c25984a2c9a084c13702121d8c68a841504f60f040ba936d026a08b2084c7630211334e417938b27590426b76880b1006345405283c12d860c9419781092d12345414080a507825aac09a85132d8a17bc66996a1262a33dcb629689039607240c781772742422498c866d01ed334e2058cd2ad570c9419781091a2a0f0405282812dda202c401850d2d8e5bec3f6836706d20b8cb5581c2adf70a0467b96890bca5becb508135246e072c0e4817726315bf65d483f318555bee44481c906b65642084d6ed1016200cb7e80a507820424b61c7ed06d2072266ac1d31acd042619296ed0a123354b5096fd078202941408109026a13dc27d96fb2d86113440585ef111216dab7dc0cf03d617bab61c3c1101617bc0e4816f02ee5bec44481cb0b6e5b0c94056fb90324a942d2964699ab1c14b7d87672d6e009c66a56fd8a121414a4956fb9016200c20595930bde1fb268ac12b1a2932861cf8ca0abd73094af58b36963b102c1f64b0d961a2c72b79cc650b162caab69c26f07425be2afed5fd0b0a5bcab64d6d32d91345668a9654ad9f0fcc6164cd38ebe2064405881710062044ac98cd303da564414c96b70d860d4c1ac932f00361c3cb59952b05c534562868d14ac0b52342994b0d87422c3207ac017004a03d268acd1529253896341871e9a2b0cbc192880310220a1c284968f2d961794b028bff2c5a2e465c896cf0b0a15b468a4bff902219d4b3396cc969b38945ff83a11699) (q (ReplayFast.packedGroup 6 0x474a7f0c633099a13b43a6912b239a3f7ea8c95049fbb137427294871fc23f7494880150a7e3f7ca6cc74d29ab168429b5453850a06441da94d487731dec1dc540f8ba6267a6ecc1831bb258aa9d9c26701b24fea994c39b2e0d08260e983f704114b7641f97b6a52b030c97146518ca25312949c65b0906115a7bed4ff04593d9609d85369eaf0404a704f4985c2072a7a1c6330a6d3cb6302940e9e4f1d4c1a64f259042556278dc6250dc13c562ad8480847732945cf4125808e5dea08fc11f04760492787c41f0306221277ac25307d53b6e07f945325113b3e3db967a9d8f1ecc43f4ec184a608b2752c2fd018a5ad21d9c3b314b71dec3cf49e794b6296401649e593ce27940164ea3859e56d2729c1492ee9386e32282a08d3b1a5434e863c9b9f373c6dd4c25ac42098a55ccab9184937be325864523dd374e01d926f29ba03726c6c4b11d4535aea458c8a943f287c696856d16fd287e2b5858516f1286e31b86290dc122de31a86270dc11e9e61e8c6507422caa367c2992e750f5621488410e06206a158c6a310760edc3cf4239868a0e3a0d3c0ab0391040695588a72739019650f88b71d9e3b040328dd303b6536475283d106d23bd2032c8b71ca600ec14f8ec70846109c1588c19085230047678ec1143e22dc7298425114e22ac947890712f6019400581411c360404752934b27e20bfc78a8f2d0d5637bc3248f2127665dcc36a940907ea1e8c11c410185623b3c7608a1f00da0f4477a835d056e19a479382e11b1a3b6c12e824f084e072c0d88b2280cb229c46888b71ca600ec7638423084e0ac460c8a1b085230047678ec1143e01b41478d6b08320cfcb8288490c2e186c3d387411b1a019c08080651e1e0b741708edb1e4e0f5475283d1034e3bd41b48e1a87ab229c483842508524d2c9f882ff1e2a3cb43158f2109da1284ad941a79152213c45688e107aa0c2c36781fb0d0e069c41792ea8d9f20ac3678967110e07e444242b19d9e3b0403683711db60ac41af8ef48563287c19c8337116e394c212842908460f44752934b27e2536417f8f151e5a374c35584431bde19249ce803b2766229c45883f505623012767cecf06b6386a767c427084a53dc29f8f1a943f22dc729806d051e109421384291d9e3c9470d81db007e3b1c6018a1f055e0a7c45388490282050c76094f71e353c960368ecf1e4a0dc41ad8ec09e4b0d9476d4ecf884a109c60b48b780da0d6476082d905ae0b547938d8d1db619a402f8371056e22dc4298f251d9e0cea792cf2529b23a941ac8ec107a20d9c77a4f2580da0b64793866906b23b0416a8edb06e20b5c6c6805f056e22e414784271ba654fc7638f2514362152792c3591d823b3e0a0836b1c3539ae01c81fd01c938de32492dd273937be212934b29b23c5426e8dd29b4f0e6c59a4da1983a30f41ce8c64957310acaf54851acee152c29f92408cbf09bc1398ab8893b1ac436c42c981864b52000c0011cd6197c164849d1e4a1514428489f852202cc4244851ab423d9232fc00105b239aa31fc0550cbd1276000896d1cd5000630086070002144c241849d014e000431f8f250c02181c25385191b4e045c76792e8893b214431f92951e49000600086490c8a3df439780a680031c44428863f1e4a227c0009295014d000631f8f251c221a244b58973109622c4937948f000200fc6d38e37093a56747a18f650aa211a244fc8510c02181c2418df48c7f2144325889f1b4e5f346d08def0c7e180c30393211eae1cb426a8f7c9bdf3684388889f1b4e5f3432580a71c22547ca474da190a218043038d7c913f192c02188511b42029c708926f1152213c44f86890e221804303812f0a31227e2418487113e3d0a6d0c8510c02181c09784ab2fbd21464288da70c06181c7a48f251b423d5c2648623192136864288da71e923c946d086452b9536866f780b510a2369c7a48f25093a3d0c220803b051a49bc4579293265221540338da12b9712a405352938952018a7a4d5a10a7a3d92428c8511d9f1814303805f00c23d22428cdef00760a34300860710a23b3c7ab8443016a135c26e8f251efa4e6c3998e370a264ca4241849b109a06ac7a188632a6d3b3eacc8f7d09c656f47924eb38aa2535a428cdef25263d5cae58eb301665f8c79295a11eca1114428932902923b3c71b52939bde110c05a97e31e4a214499492929d9f0d6c767485180760a34300860710aa21444578873291e038408b80a70e72129428d52938cb637bc71b806300a64a4abf1c64b2f9a18fabf0c0c125a95f7e39c851aaf9b120c3028607092a122405397cd1e855f7609a93ccafb7193439786e2a653050c0a08ecf26523d92becd1bf23861234b1757d78c96124c31f551b8c8a546aa77d4ef24dd5f560f1827f0bce08c22cdc5c70b355f4e07e941cafa31de42ae57cf86d20d7c0e357cd8ce211e2be5c6a70bfe17e42c28d5083cf07ac0f35781808a5e02be4c0c709995f1e0c997c584f20712be1d7a52f3616d2be0c65b0ed15efe96493ad25795ef632a86e0af775e9431e84c30b690e9e1d388b497c717f45f155138e961d34a8957b983da1ef41f557b787960a0c21e49a7934e23e421857b59ede1514797544f87f2513abd9c77924895ec6314863b0ed1513e2ef944f0e415ebe3278768af5b196c22b579b8896) (ReplayFast.packedGroup 6 0x471423094d9238615440eb49b180aa138c028885b1fb213748e0813d237e0b1c1669127236e1e44a8d485b80a2015427184dd238211ac06580c700ca3b141318735032621348df848b037246dc3c885290c821a2c4b988b105ae3f6a426c4f529591cd623586538036004ca6445298cd2199c8b3813d237d11ae028805509c6194c8b3846b1fb2017c01886690c82125c29487350d161e442bc91b70122218c454948f05aa449a39ac05509c611ac7ec8051092e194c8b3805f006225c44b9886911620244a4781b1224e1a1616a91b68a530154271846b1fb20144329916709ba470427291c50e6a4634294868503ae13d42df46858b42530c3a684cb0a6217bc27a971d2f8e1de4a49452989c601540328ec509ca471426e91c10c1e14a42d08189291a5362294c4e509c601548e2860d08d63f6426e91c100a2194c8b38735231a07bc0328ec503ae392c27a974517fe132c796881b0bca1de43b441d789c601548e18445092e017c01880b3051e190475f8ec3237e5f64a6b963106122444425811b118a216c435800f12d6537ca48953703ae3764a23446b80a20154271865322ce19a432084e5238a13748e0813708d6132c26685170a2a168431586230c661c442f291c32b6646fc033848b0aa211a4425876912d61e24342446b89c6015426e91c109ca4714028865322ce1cd48c680b30cd20a3c27684f5237e019c29484410b42566c3199365219200e423589111eca003a235c46b0a9e14c2294c05509c6194c8b384dd238213d48df8067088213b427291c500a21cd48c680b30cd20a3c8e182d7224e00ec9ce88a71096212439f852908d51cd636494f32b3646fc0a591c3060e122cb17465380aa138c26e91c1027a46fc1568051058e0b3c8938fd9273a22bc48786670882190427284e300aa471426e91c100620184a8294d709da21b436b84cb231a168414880b31362470c294885480a3138c02a91c700a20b448b341ef8d8a169c267413d89ea5db2028c05509c613748e0805109f207bc095851680a301542718051219213948e284dd238204f48c686c9019a566c0fcc53f2385052e06686c9060104f62718055238e1ce4271805509ca47148e38051219200e40a591bf027a13b405984dd238207e4033866b08820a3c426890908ce0b842468fd883f313dcadd85a105c256ec09d80651d8a07e428e860d07bb1d5429b41f99fb200e408b85092baa037443888632ab60b7c8db413d80aa138c0a591bf00ce19ac220828f00a2432401c8ebf09ba470436b918d01661ac40f78517022e04dc7ec81ab091a023443088652556212c05b884910e6568c233813d01ba0c2418581f928b107be02a84e30e72471a0a5c05509c6471c0328ec509ca471426e91c109ea562400d8077099616a4131860f2a1d01462718055238e13748e08e0f22ce0f740288189029646fc27a95890036132a0c4c0c709f2132a0a5c05509c613948e283dd09ba4704762806522ce0144abe860f1166052c10980cb1d7a07bc2f986c508160fa20a5c4e509c601548e2860f00ca3b1426e91c10c1a014491b8fa123861544abe918d0166194cb91873503e206247ec8031091a4bbc488887701ba045c0a5465380ce19ac271805509da11ac48888b1273a0b64893405180aa138c27291c50c1e18340328ec509ba47042d085a70b5217942f391c30ca613b427a84f9237e22cc33580670aa2432c235817b122201444588fda8ca7138c02a8ec500ca470c0b084dd23821b5c1f78653237e019c2a8873504b6157c0c48fd9006212349778cc317b2345c48880d928a221ac132808c8e6b470c76280650ca646fc2a8952b11661cd4865817b2d4a2e4400896bf2ede3092865c0651d8a068495f8fd90062123497790b9913654da39ac55d254a1de4b5284cd0e4f188caaa4653aa565d14ac496bb0336098a1eec05509c6019476284e5238a13748e083dd0b4e1c9c95d84e300aa13948e284dd2382459c1ee85a12386169c44e80651d8a1cd4a8784ed09ea46fc33580670aa211ac48888b10e725d043298fdba73a449a393c72709ee144a39ac0651d8a200439a851309ea13e48df855d2926347495f848d1fb50f76271805509ca47142f687df07b9426e31686250d510f761ee805509c613748e084e5238a17b491b80651d8a426c3e9881aa13719bc7eec64f2aa90f763ca84e300aa13748e084e5238a3b1403292370bda20cc225881b0d8a133c01283dc9f431d543e14e0f89c6015416891c69c17169cb91489d8b52084c2f74189826e052e39c851680ab5eb47ee84dd00aa4e6c8664055894e12948658fdd2736434c7d0814b219e3acc94880552a32426a0a5d0cb00c200c47ee84e521a2383c70584410a3e16844b6957d213642e414680b30d62584ca9695191092046c08c80b729ae06240a5889ca1973f7426e912d09364e6c865512da25a44acb9290caa25b5c94866512b9c9613d494e80110026544423e512989ea11f27eecfdd1fc300549484fdd9fc23f744b6803909ba13940d5853f22564d5c2a7912d29aa44a4bd684a5093647548e691caa25b25b489697ad094a126c8ec91cf239b5464a6b512b92da44acbd68483094a126c8eb91cd291e0bae17588ae9fc33f744b684dd09ca18cc312929b08ae004c29f849b23a612942678fe123b216848eb51d38e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1daca8c94dd0b7227d44f789e913e6209c379968d13be0fac1f893b70fd227da504ca33089211342af82530896598c40485b72a32537450489f18bda27344f88a0d8afa27d2504c50b29ba28242c2858314e52826a8c94dd13ea16044f14a0389624ef24ffc6390c4e18d4317857f0afa15ec4f58a9914d226f60558bfc83f351640fc8a328f8f159c2b689f083f307e452194590f8e5c024cec0ff27451f1e223844b089a15b43e3942b2a8627445038a0d0ad215ac2908a0314261434285850125ba26f45088a09144612c441792352a3e421a3e3c447089611343e38a15253a15a45508a8714ea148428588b70a022a442589235210e138c52b47c78ad615b43e38a4d150a281c4a0c285078a05d476093788f8f18e4313876920d215b42dc844b089a1f1c4e885f325ba4f4451183f513fd1f1e223844b089a4a745468a6b0f4629c428885070ad214844f18a67210e165c91a92dd1282138c511899d104a1f1a538ca8d116e111c226856913c646ec5384a6b8ad229aa546d29d088e11342858501116e2a5c54689ef153a46ee368817510a12a36223844d09622a3429086d12122135c9204a97888e112c2268a570da22a5c84384e32469295e224844b089a49642a8924a9487290c2b58a56a0d3485483484d720d9295ea2c8a329487516451996fb03f246ecb9d8a2314860fe41f981f1089611343b18a5727a217cab9dc8b5077e0ef4b8ec56d13e946ee0fc906d089a46eab7dd4592e0228ca8ddd6fb0a7a46ec1ad90ecae0318e431386350c5e159c51e56fb888e1134907c53f0a96483ab79d2350aa248ba836c447089211349078551241541a6224844d20d2154483652c79afe231a90ec0d9258d4856224844b089a48542a8921cadcb16144f85459a9ba18e431394590ed139d6a8c8585149b00ac0108027003227924aec4b112b9276e224844d2a32537473a89db0b0a2932a2cc449089a157c12d844b2cc6204427f8253101216dc0be951929ba39d40158021004e00644e689ef13b627d44f4841f0afa16044f889e30a1650ac28689f313a227944dc86f303aa12c413380ff28b12736224844d0abe096c2259663102213fc12988090b6e5464a6e802b003216142bf8583153e2a3c5528a73285614340bd8a13150a27340b480d9096240aab5ac7a3104a1f22867c0d9283907e622681f90a7a152c1b48357219d07e6223844d06d20d5c0fc90c8acf71dec1c8567783c20f9a295c5fd0bf614aab29c00f123e1302b1ec0351cf3192473c4a6794ce1454258929d14d558d635784d50da93bd61a18391071e202477a562f9d324a7a158c77b056157de32395f6ac571bd43799621948e532453b52c58c8e1b549628988a64f4c9c04855eb8cd65b92aeac5bd2c91572e13a8120a8df09d4a37860aaa871794aa1558d84ea4d8aac3c27d08264d62aacc3231445550e225844d2b0d54b62ef85d1141d082606c82088a834894914854124214a762f3929caa3f03fc26b84e3277a4c44a4e4bfd8d4e2ff2a8cc449089a543e0c9855ea8ab515438f54f3850a5cf2a6ec7792cc5532638684490896044c27f545f84a6092c1185405889a15ec2c185810ad227c4552873515294a760f18938a3b304d4013801901e1475e42094a49177044c45d51d584f205d411851d383ba05c411851cfa7ca5c94117515d8da24d8a81cd03922b9473613c9652a397177c5f343ad875a58da8e2c6550dc939960c98e64a387206c2d583dc8faf1f8c3eb881aa38313d4abf51bf8cf21e14a6d51679efe138c6f8512d87ea1f2a7aec4e309ae3d72893c6790ef2536a7a9c4e109ae3d4a868c6b90d76206a866d6f318c1432e3a685369fb7031406386ca9f432044401879e9ecb5c04b7d91550c82454a75fc75b0ec218f21d9c83f076539ee0cb85609c1f14f48484dd98cf21de42404d17816a0382661ced506d926c632186692b1922963a6979a8f171f94bde473583261c663bc85608b8309ac2e0860a8d0b1f1c99b87188bef1e14b1a446b892a17dc94f43d98b424eb202ac2832e5d0146271805500a2120c2358fd907b221ac458939d0e6a449a1ecc97300aa138c2358fd9006201442418685224e4e74457886907b2471c24f82df13610f662718055224e4e7445392ab08d6014426e91c10d0212b4a7984f5231a568c18383d907320b8c9cb81d727290f669ce88a72556568ca6f88af10d24a3c324805509c611ac7ec803100a2120c75f8ec3236e0b348b3866900be51ac779830b06121a2434580910306517c08d87150f16376446e83d911491a1602a84e30d0a25cc028848300aa138c16c82c7238e459c3208bff8cd2552239ac0310e6926c68df91b710b706c4a9b4735858e0b548b391b70a53017c73d446b80a2120c2718055094212ac8df91c70c82199c16b82dd224e46dc9ce94052a91075e33e82cd25920b12028c4e300aa13948e284dd23820144320852903ae183c23591bf091604e428a851d09da1c4439a8fd92a0a212caa1473589c6015427291c503ae04e402884dd238211ac8df848b0e6a09e4426d63d159511ae30784f5027214520ebc05509c613748e0846b018e032c00d80651d8a13948e2826303ae46fc27a9443109a11f42ad862b0992169c40d860d0e76144a0ebc05509c626c48b3885b1fb213748e0846b019a4634011805109ca) (q (ReplayFast.packedGroup 6 0x6cc19b82e7006a5c1254dc29b053259da539ca2105360a6453983f907ce07844fc4a9985360a5c1db967a94e729cc5104a9789b2402a1cbc76b072d2a563b688a2952323dc49794b2951f00f4a724a8d8e8e55144694a8b950a5ec21d7c29b052e0ebc1c8838f1002092c21e4a8984fa5082543c92f27ad285e14193588d9f285c19286ce950b5d7c14d8295077e4b74bd1836c9503064c04a4a4b92ea4a1414a82970de626d438f807d0d020b8a367ca170d9e292c193851894ff0f5c1ba837725d529e61f891d494ef10548ea4a7581fe4ea2539c3f5143929c64fc83f3143929be07f87ce94d709ccb7c4a4b942e28ac1938a4a94d3096c1904a678ffe529252bc2732e51292e19286370d9e009426686292cb61b945258a3f14a250ac4df89f90d9e03641338a2f146a1bcc07f84b12865294631480170bca4a6c4ca4a4b947e292c36789bf145e291407f8821293a26344c7892f11f24ef42588a3513de28745268323144129361fa88c694971b4452246cf82261c343674a498bf6075413390ce948f1734b5a4a438bae4bea519c17507820db24f7c1ed13dd289e14d829908164e22511c70706411fbe3f7853d0a7e43623f7d0df0a9647aa3e7c82b27511f363e787ef0f9928561f583e714271b1c6b2411d84da0472508c2770de6278a507c227141b030c9e64a0ba37e4f12504c54d0a8a47fa503c6690c8a1a2a501c7770cfd27fe07793cd008a52c24fec5d9133d27d6135826904ce2b924f7c29b05321ef41f749eb84d6175c06c928693d316dc2d887b10be9279600c825b021a04440e58125038d278e41795aa93bf09d49fd49db891e479a4e8c5cf133d27367f584871fe5272e244849523e9189e3888626938f1f9437449bda7ae4cb447d499b91f64f744c548df91be22a24b1c4952351252641f883b0665250e41e96609283106c0ea8e0c92731dec1ca4405880a3a6a3e3c037264d18e620383328c6b49e48304627890614722cdc76d1286266a29dc26f2df114862768518889b220447d444984b613fa223c0ff140507e64219756805724bc47684b12e064ee2013c3f727190086b6f89568033008400c951929ba277a010c449089a00642af824b03f2598c4008611138d00660fc8021005653cc31a853b0f8e2a9ca9680191546166c31c88210492148449c8a9a8033006429d863503f2008401594f30f8e2a9ca968447141e2524313856914de009c287836914fe03bc83447c78ec600aa31cc1f9004200aca7986350b3614ec5078627089a54b44a488210a422a6c49c82532f9e41b429e92228a4318d40fc8021005653cc4a0853b141e189c224844d0a42258c2a9924c8c6b159c313c02103f218e431389ff152a0a14308973d106e1da2223c1f9088e1134317d10b21f614fc91e453b805600840fc94a9139a07e4a5485670ad226f4537402b804214ec2b381f90c72189c2b5802b154914ee01081f90c72189c4e88a9500574dbc3b4402183f218e431386350c5e272c01089eb152a00aca5489f48057008450586350c5e189c31c89eb03f200ac2238019089a05ec0b4910b21f6112e29d90f8804307e4015801913fa276c3e389e302f620f42808611049224e42b6802b0042009c00c89ef13d2112c4f249fd93b607e4a5487c68897112c22685210962284c2a5910483f347640fc49f58b0a2a624e6c9bd139927ce13c822d13e3094c0e349df8afe28324e8c57d15312736a028a689397182431c86270c6a18bc3e3857f13d5271ea6e95192dca2a924e1c3cd034d26e641293a883f327340fc970092930fc41fc92dd1445250620d84212ab2292245bc82f0e3d166e37986f51516532452441f9939a27cc285859b116e25244f8859b139a26e44f9850b116e252454381f9066a14344e18a812c5620844e38a790f4617f42dc856b0be6277c9c8894114960fc43b993052681271e4e385fd089611349e8929d14a2281c20e81d30f4a15ac1338a852722515c52549c781fe03f4b104949888e112422689491422284c26e8a1520ed2526224844d1412295c26b90910aa242122cdc9cd137227cc286850b03f20cd4a1595430a02166c4a489fd1396271c2588a1309c61f9452b4949939a111c22689d1129227d454449fda85603644fe4949939a2744258856b0ec62a7a2cdc5fd1502270c53c8a0714ee58ac13381d50a4215ac07f8a852722292c20f818b111a221494289751292166c3f784470892515250ac55120e5284e223844908961134b794a1189c613544e84a09888e112422692410aa248ca4fbc4d7246527d629090770fca135470749f3939a15a451349b99372142c4f149b99372278e2b6856913c526e62b689b893e3106c2109559148d2746224844b089a41fc2a8908693731434280802b0042009c00c844b089a26e44f289e913e250acaa189d113de036429084b1210d27c601080190056009c4f289f30a9e111c22689f7116e2a34368817b10a1277e5428aab116e2aa4368850114ae12c454749db8ad65c724e6ca3329ba273473a8a84939b28cc4e68449089a157c129844b2cc620242db951929ba27c24e6ca3329ba18e431389db0ed25464a1589cd13a1276e5198a0903f20cd40f889db139b1124226855f04a6112cb3188090b6e27342f949db8892598c408844b089a157c12d84ff04a620242db89db083e) (ReplayFast.packedGroup 6 0x64b614a7180324c62531c0191739298600c949e94bf0064b574a5d80324cba082c0190209295600c93e894a7006497b4a4f80324252526c019270526ce00c89b2948f006499841cd80320732520c019261d28ce00c92829463006494046eb80321baa016c019005918f600c863c93c30da473249df882229124eec6a113b31de4ac749b7904250924aec273086522de4128a4c90ff17244ae4721904a44b232fc6f5116d075e03c81d68bef135cbcc45eb8c0a5eaa1d8c6791e2901561d880548b9719147154097831e025a1eac2770cbd08e630083d4832b065411c45c1893644aa087c019060e1b3c08745118cea50ba1d7c5cd2c890e5e2158b0c85d3099439041b3891e58c207ac39b292d036e1cb80f501b6141c51c8a2b065a28842e792fa81b706cc06d8637004a1334b088397075e1b3c5158a2f146a575451c827f0bd61444399965b05d10e5e1cb80db0b8209ec31486370dca28ac09a82e88b8306cc06d85eb0b72170407a8a2125f628e22e0c32b072d03d607a813500320a6c14c81b3271228742e583d1145618dc31485c10e221b9406d80f504f61b3c31d8631002e0ba42dc85e925365d4451a9649145e1414b4d8451209a469426e91a08b9728ac31b86290b821c44372829b053206cc9c48a1d01b603d413d86cf0c7618c400b85cb05d216e42f4929b146a592451785052d3611448e4805120a9172e09a80f48b8328fc19780f487b70cbc51f42e9846a08cc939939b1329076631486372b0103d61d789bf07b617042fd81d904e61b3c07e842105360a5c07a82e913aa290441583a1086623dc1238183030a28642fb8a308b8306cc1cb80db004a18dc51a96110bd2078c2668a7905d2141cb2a43db87b60ebc1cb85c114c203d417489e10b16298a2e0c1b301b61b3c01286370a0e29642668a5d2c22297c2e196488b3b09cc43c9285263a23d44c587f108650ebe14d829903664e241d782e914a90ebe14d829903664e241d780f513b90f6e1968396875f036c14d829903664e242c5942b14a50e5e0d980db28fe0dea198c82d13bd0ba63b181b281eb036c14d82951465036e4fc82e9137e0cc417480f505360a640d99389144229c4134829b053206cc9c48a1d03a628ac36786290c6e0cbc3728a3f06e620bc9d58a3511ee1eac2e588ed0b3a359c9ec80db2eb24f22198c32b137e0ba607a88e305360a640d99389143a0cc41d78a2105d203d40ea85fb0d9e099c07e842107ae2164123839711de233c4738a19118e10b497987f106e2262a1ebc59105360a5c0be83d7143217dc1c78a31030a0eac4ea43d782fa18ec014818b1462142c29b85072d2a157a1d7c33101ea06cc51a873306e50e5e36780fd08420a6c14b885911de231c216882b073259ec520437583a652ea1b9c83727fd0cc63678117066d0ba6174833107e62882198c29b053206cc9c482e914e2293a174c8e301e90abe37a970c81eb28e407a829b053206cc9c48a7114424abc54289d50b16290207aca390bf227e4135829b053206cc9c48a1d03a617043678421052a0a5c07a9119224a0c2c18482af147e20b453f8a19075e0dd2157c29b053206cc9c48a1d052a44941eb86cf052e4464184830b055e286443f85f90d9e108414d829710624e9c47b88ef048e0e5c45142af8d9e0c2418585f90842291a07aca3913f209ac14d829903664e2450e81d30b820ba41578373066218a431b8297002e03d451586e52536410c8bc84e322e50ed6135933486e727e44db8a20855f045c2fc829b053206cc9c48a1d0d9e108431d86290c6e18c41858309076a2864157832b144220c49d38a7f11ee091c0c1837313b246d405282df1fae46f43228ee4876b1b3c184832b06eb0a6c14b85f7146217e436784210c7618a431b863114424e9c47b824702fa06141c783b513b10ba651c89f904d60a6c14c81b3271228740e985c1004a005c4df80ed05d20dd41ed831120a50f6e367830b137e03f42fc842107ae0f6c50c8a4794fe20c443fc32d14410f6e2fc86cf08420a6c14b85f714620cb45108831274e2a644778a9514810dd600b802501da26fc4fc829720860c4606c8a2a85d31b3c4df80fd147217e4135829b053206cc9c48a1d03a60ba43df8307147e0ccc41683af20ea28641ba83db276a0c421edc3af143206cc41c882d0d9e1bd407e85f905360a649c48a1d084218ec31486370c6229fc1ed818306e627641e391b487b720b42fc8859048e25544c188e7273e1c741ed85b90d9a1e843f643758d9e03f4210829b052e410c82983752839170652381b30d9e0cac19689bf13f228e451f933b0dea20b4467931d12b6260c9cf85c10e3a16e451a86cd0f6221fa523ca3905360a640d99389144227e453889b7948628aa1bdc6cf066f0c1c19942e791de4c7447b842101fa09cc4c5837b048d06ce545829b052a2884522882514e606cc4fc8269278223c44b482e706da05845238a3513de28743d281d32c850b9e9e088ef11ee09a441286cf0c760a6c31486370c620a641d483c1078628644ea8a4103061dbc2c5858d14725a6c2808a2f0bfe1bec76694bf039e0f9c50e41b383660f041e189d50b0a29020d9ca9b143a2a2c5228a73144220944db86cf05360a5414b829906da05840ba89d52f6209bcb3d8431143223cc1cd8183111646d4897916b2322))) (q (ReplayFast.packedGroup 6 0x277c05380012b423c7c303850f09463c4c2a895c51df20964406c0a700021804301876302ea17c212cc80504a2029c00095c50f3a10f4406860504b228f45af835b0ec60fac5c983f516a928f630086050b0615fc3538d12946b277c700450f8a1e0e6412f8251039628be05380010c0218143018b9b0ec617b2515d5a11e79289e454884f2a6528663a383408a1f28641e1850e94430f045cd4a1d806a4ff250cca192b4214fc7744a199c2e5674774825f100a180430282511026072c5cd879f0ca214f476f4a058d2e18f24f7cecf0c79279e44d861e93bf029c7ad8000939f138cb7a49c9806a4b4a4e2cedf1d8a0b4cae38e52935f0f44546461f8aa24bba2ddc0631bd1149e01f93fc8a1f0f0430086051735029e2dc8259014e143c53b85ba8a2b0e6c65640a7814e180430185150a4e34c22e2c5670afe2de22ddc0a70c0218143b192768a4f171469d45158ba216ec69a450f814e180c4e284d18ba616ec5f244b58c66189437240a7896a27244ef80a7094a143c30086070a2512d628786010c0e144c26984d909b612d4798861f1bad12d625280a79392273c26d85150a4e14544e489cf09b6143c05386010c0e144c24d861f1bb9029e28a89c9139e136c28786010c0e029c28984a70c3e35c2053c5151392273c26d80a70a1e13444d78033051e123c03084430c02181c28c8117011e21844259505096a212430f8dca8a2b14544e4d5991391273e4e789df93be3c647b084e10c3e378a4e7c50f0c02181c28985150b72097c300825104b2180c2538d9b0c3e378c03181ff02c206ac0e2822f163616f458c45158a1e18043038d7d139d143e30086030c0e1c4428784c913ce1ce40538733139e3d8409a89df0c821454241849b094e3cdc6cd8061014e3844344896b12e2212c4348eb30b3e38147a849e793ce181c301850f099218043998df5139d279e39984d909a63cc424d8f4d094e36cc39c8711014e279c4b68e7293cf3844241864513ce1a2439e896b10963acc9b08f7093cf110c14686450d122c5c4b5450f8e66143a40bc0112ac5143e40b880d13921b2c4e7850f13be3d842698f3093bf137c26c8f188a1f013c311845b0a1e57424e7c9cf1bf6136c7b049cf89ca13646f149c98c06181c99095bd13923cc42728dd69393137c2708dfa938b18043018f8117ce170c5fb49c188b2115c008862108f926fe2ea899e93771c24382863a918f2d4458783f516211c862bd858316f918ee3b2875d0c7918de4b594468c530d341ab9592803f007c4df42e7aace0ada00fc0db118e10544fc801f118e1c845138a1d03a6036c20886cf05ce0c1c19980db07e218ec31486370c62141c51e883120ea28aa463c01f14891c8606d89df14410f5e1e0837b815600a60ba81c8803f0b9c00f85030a0226fc06d86cf147e1bd451c872106f609d4586840f1409007e1738029003e009400b89bf118e141c19687391376279c5328a7d07ae161c54149bb9442036c1f886391471231e4638a3e91cb20949c248c781b61c844fc840f06f51c863679473145518e62ea92fa8b2b208436894c08aa70144bc6939c87af09d436780fd01b60fc4014801f052a009414b8017274e23dc440812300fa0b8c1e697270b1227521bcd3170ef2533219bc6d12e0d082613385e104110c462eb921c85cf0c4417380db081e27e2188c6cf07ae1c4419b42e7937e0c441eb82e7145e291441085ff143a1e940e982670d9e03f40f886f50842036c14d82971d6e292c472888d0ffa529c0be8379071e2862188c3d70622288420880da86231b3c07e80db07e20c449e541858306061455442e78d9e0f5c173871101b60c1c31c8a4485cf26fc3df81f101b6100c17343d787ae0cb451f43d787ae26fc5108a39145e1b3c06d83f110624e149d388f7110223ec01888ef263a24bc97d86fb29664f5ca04932509b6154c2ca87208aa7123406d83f1274e23e441885f90d9e10844b3855325de242c48c85bb298d1c86a5993d728124c9424694c7123e245c43589092a6e15cc97743d7947e1c8446381d90c6e00942668025002e03b43678421137e27e451580fd14a228d41eb8a48918f1c8419689bb01b6105c4f788c693771c8419682e781b6105c4f786cf01fa10843148637146a27e45228a2f144217ec3d181d504ce4f0437d8825128223bc0be88a30ed60b9c5318a189257121484148c78d9e27044dd89c5139e272443fc92b10fd1c8676089bf145628bc510872128562912390c6cf01b60fc44129385118e23dc478892f12d25034a598a3509ba136c4f7872114393b0620780da9d7f5c6c599856d18e91a6e03b94168d271a6c349863c9ceb03649844e0f83da1ef4a55853507d533e667c84cf0d8a1fb2706c27926da08b26b3c11100590eae1d5943897fb1fa43a6961526b50ca606094790652560a2e4c0431e660fea015c5c90de600aa5cec28d29d52c362ea915c955709b404493511c492aa6afa95ea8d1f00dca6b80611222212c435896b01221614a69468d8d1e184c346459f8066167a33ac6752e852a9e16883208033006475f41258032049234ec0190d392a9600c97c295470064bc04aa180325eea54fc0192f492a7600c979e83cf00640f34a9b8032508a54ac0192ea92a2e00c9760950b0064bb34a7f80325dc234cc0190d3129e600c96c894e7) (q (ReplayFast.packedGroup 6 0xb274ace9516514c3e98a8d1c903f207c633528795364a1a982cc530ace313a301c06d0c05437e98f90dea5ef094c0678a3294972a6c52552f38caa1da26e7cdcf03b54bc632a92cea5bf143c0bd52d389a234c42e38be689a3173c26852cf946a1da211bc417046e17ca965c041203d42563c09094a57f0d7c7d052bb82d61144add529d80ee064c24052879c22105a316c6210c5a1da290ed21d14f14a0e518802d0a1e071a906c6c705fd41ae906906aa5030bf47c08a48a41b1374906526d9a0634245ea85d91a064bec66b525983261e1a829c66f0f0d2c7e4638b1e99cb0bfc17e862b2d45327664e8b73168e0e745ac47d98fb21aec3744ca98ef2067a64ecc9d07360e846544b49aa2e327c5a48b5a993f327c6724f9f835a06c47cf4cafa0a632ba926c557085d48f6365863c869f0d3c20b52238c9a1b9290ec04b0391486e32787d5147d48561f787b720e947663db87bb0d394756338976aa387205412e8562953b1b2c54e51bb901246ea7b8cf71149146fe35e8a70869f0d3c1f751bd94a61b8a1f1c6c707c546ee3658782a36b1ef4afd519f8eee0b128bcc83f15193e0600d8f8087c70f8c17f515d8eaa4d5a8a6c41501e544b63108a2aa257000423f512584f608ba884c6031455441658789948213042420b50d1a1a25c2424a96eea1f318b49ab50df84322652868d07320f6123c7c74f2d9e5a1e0431e492b925641cc245907a9257124449550cfa19e45342459152a19f12442429156a12b11c433f507f809a57427b0cca31ec233d283cc271156541d63dd863ca0db10a433a9322a0d306c40d68fb0a0a741e40d68f82995f41e47c54c9f995e327a65dccbb221140ae813903109aa40aa64fc39f193d11f633a847c8f071e0c3bf863ca0870c1c367842905ea0f8451882629faf1b142174fcf860e1b3c17b863a8f2f1e5c3cd842e9f03008c0cf4f7187c2098a7b0c39f16c13cc60d88f309c1301dc7044c9384f208b25a0cc9307362d027adcf5b2422122c9054f5b890a124490c4f5180ca361c24a8f069e9b5824af0900f090e404a4b1d19f1e9a258c7e74f4d890e12247e94b939726479279ed70b20c53cde52987d70dd128560608a1505f93cce1b589c29e6306b47d24f27add63f9a3a9c2ad00da1d4c1c48a530c792e4e5c9922c93d327a42f749ef81b60aac4f74f1f84aa09341184f198442085c1314f15809e57424e3c655138d3c4e33491749e0709e49524ef98fba28d2774c4ff0a31070632b86e4837307040dc82629dcb017c334954a9dbf28f40784ecd8d4620ec9a182b10c060b12762d58f0caa2a2a760ca9b04c505460a8802c824f04c409382629d6f3adc81f864120793ade3228649212d3a963798cd29d0f28c49674ac595922b141ce8ad899d7079c2d94ca5819e00b25a7d509053d08ee6528b4f047532d6675839b19693a0e01d92cb1a2d39ce375855e9a2f00ec68b4e438ef2599a106c6af041938c606580c71321387e3e2861498f731ec62c856f1911385e819913903fe427268ed65f1a3938460f481e583ca00b2704c55b2875378e02581b5037628f46f180ef041e19da657c39b074232ba083c1072d51381612693da9c03109c0c882629bf7564c9d64df582de05dc0874de989861ee4bd384fe9bc7007c51e804b14aa03ba6eec8370bca18426ebc5570b4616946e9c42f0002510a1b1c5df06c5372e2ef87cc9b670a146cdc193038d35f620194189ae3043c1904cb78626052a656c4f52729309603a807104c52e4e879900324362e4c43188a90b96452c2a5896d24252e4e030848f035200cc0484b79ab6a14d25aac20f04c52d460648262963331546258b178da23162530c3a914c12c3e26684cb0d8a16ca546c7790f3d2a0e250856294ef29dc0d881ab213929de7d981ad1f391ca63b48a650e921d2c3944a65ae561da234dc64905410006000869a8ceb000433a4a5380024342528c00123850f7600083dc8faf00043eb4a4b80023092524c0011d49291e0008f26948b0004b024a3f80025d0251ec0012d791d560008754946b0004bb44a2f80025d12515c00124d9277e000976e9323000495f41078002041a459c0012a551ca600087289037000496f475380021d4a409c001290520360008a52900b0004a46467780024bc2302c0011321180e00086768c03000452345bb80024aea287c001116510be000881a84c700041314363903e1f2212cc26907e610bc9c7425184f251940e340a78fd61b9a031c0010d3611f2002c00d000a0382000c0630b76121412885510002568428784ab0c02181451a8e310ace15b468e880d16e1000612c8063089e029c0008603044e38041b14603814e570c00045bb8b76390c28745bb80c614f451542518c0218141288b9b04a2018c24286010c0a3474055850e84bf212c47e8e8684b3018c227853d1c0256842dd425184a2018c22780a700022014409853d1c02568471895c506ca3c0c12c879e84a3029c000825f0c0209443018763078a17c44e2c175038d235e0fe8dd28c0f19ac4504063814e000412f860104a2180c4ef80631bae28bc3038e09038d181e51789df0a1e06fc7008e1e80c756844ef8f1f0a1e097c30086051026181c51a8e1f00c6128c7898551147a2e6c1ad81bf138a0e4c7628edf11ae0b4c4878e830c3e0dc42bd8cb6947b) (ReplayFast.packedGroup 6 0x1ce435296dd0a162da4ac7856d0ef233fa4e5c9db13962732b6fd05b06d6152c81156dd8d4a142cb384b7f8b0616045bf56c9987a0e846324cb189f2098a613cb39184e31225c0cce719620e6c5c056c396160e6c5d14f739ee62abab5fcb2b2d7b30f41cd8c1c8a2b14546704f138cce3c4ab57d6af16655adebdc85ecad2326d4b488122ad5f310c1cd8c209ee73dcc5645665acca2ca291ec777247904460cd8110ad531ac473c4bd189c6402a088c1112db92efea2c8f8a872f0e5c5df8b11073e2f424edd1ef13b63fa2b51c4c5019d4bde12d92f6ad3b2b2456c83a1155d1b7e77c87d10cea1b7a885d10b2d2b5a5427084e3240d5a5683284df20c152865d380d9159151e6a4095932e454c9eae594a12d212ab6556969509be51e2556d1f1240e134c8fe426b84ea09ac5565235a3da5bd489c4e95ab1e1de499346a58d4a48d474a832d173656d455c4e95ad3a1a94b4d96a32b1e1de474a56a3a9265a76352923517362774b2a46a58d461a94a494e7b869a53dc73d569bad3647bc24b8fe8ad3712442498ff2ad2b47b426c91e8a9cf28f4077510ba3e247b4272905a9ec34a6c00a83dc978f28d4bd74bc3978615f45e34cc1a2163d847f44b57a9ce49ba58fc1150a1d231e4638b1f16ce0fcc5ab4bc7978e3302b46c7e50dcd598eb9281c8acc32ca42b68c4eac93592445a48df874a237c937565b8a1603ccb29d42b0dcd59267bb96458e66029ab20cf772c6304d4af154adaeda52b2b15c49720094a7694e84ac90870a0c421843cac43382427f56158fd217d2addc2992b755826127825d039548f64048775247958163588e3687c710e41f1842ea5fb093497e55fb8ce244aaafac621274157869d081c885f30be419055d98e1a22ec0899738a46b48d4ac755d5916618f2a56d5b508f252b433c8394ab93560cb3e8320ab8f1c340898320ab8b10bc33a8786ab870044bc755bd8f060e42addc6c70c7556c609a8f14ab5700dc0208fa28d8f1b0c36385ba871b2de4a7b431d887210dc1f1845f2d420c74217838d1ee156860aa834cab3b04d4ae85311a93a4c449445599a72a12b29fcd28901fe4fe2ab3c3172d6d545e37a8532a46b1de475f510b892612147f543e9907e3a6a0f2c3e907d60bd40f24d61adf210cc67dcb631ac13306a8b8cc107ee33ea83bc0072dd118be29f923509ba41da225d10b0c5e1524225502d89c640b2684cd0919ae0fe45ea4e8f8aa22aa26adc6450cd23a3a678ca4f06412d962b68d5a96bf2d7c2b5856d16c92d7e678858516bd558e9c1857f19124d84621555982aa26ca2e2c5c51a5615b45be554b8a9614f48765517978e2f422ccc1d50b3152eebdc85f0a4f3094ca5d42238446086413151bb83ce16da82ec0db044a5e8a815c81123753de6016815582aa3de252dc83d14b518d693c86352a2e134c82e4cbba05632ec26e84e321ed1b8e32a8a530fa21b8aaa2c6c109915356acd863329a9133e36084ceaa874a84a4e552d822e57627ebd68f14691b063608fd6aa57432c38c551fa97e1b9aa8ccdcd09c63bc2a8bd27920b547d6a8b91ef090a47d2a8bc48b0922479aa6ec04329b94fbe3fa93eeaa234cbc61d550989ea5444ad954f1849a13faa75c3432df936e66dc92ee9e8b5afc26684cb0f721e5a1f2c3e51e8a0d325efc5d30ba22f7a965c03d2595537601d803f204d534e59a856d18ed5306a609526a99b55f4bdc9526a993158c2ae819729b15306bdc95c88efb1da4a80877ca97f19543ee8a530dc91dfe1c8877f0ed13c6e3198f1aa977092c116485b891a216a4f2c24d13c925061348940a58b138c962532984de4ca2553c649093918a63a786288f6f1c34553434b8f6e0d2a6f4c7051bd10ec6253845c80ef01dc1d8549f8b42188c26780230c4a14daa4bc0a3013a02a400f802c8dbf1b7c36e832f003e18f2301c2ad0c0552362219652a58f099c963468590421a12a27c825289d25062fd8940a58b1ac496253298dea4ca205bc291016d04fe20f813e8a67175cad8415b82b614caa41c2792e7d29ce06d8a728a4f19a429353b9a772311aa3fcc6518c215c462e523d865e007c91e4bcb99ce17645e54f61891a479a3bec77d0ab92d365a68f608a2b14545be547989aa47e27bcc15904c50d2e1a583e89bd737ac26f84e11bed37ae7bc84e31bd551667f484e31fe9515e0b781c6a87718cc3639053085d50e63758560a47b293491e543384e22d6aa17d42f1f2613547cd542f89c6135c80b4bd38b9e2f4a5f4c80507b92f4e2e885d317d117562ea85d717a550960328f5303b5008641180210c15508e62b8c3b073a306a251ca810326128c0e554219666321c1d08c42a82f4fa493d4f2d9e5a10baa02d61118f94e0e9c18b26a7ff20d43f65379a6f2310a9fdc0cb09954fa607480eb00594cc69988b26a7bb517499353a3ac9230aa993ce95264e4e8c59953dbad3a2ccc2c18c52a7b309a421953c9a792314c2c08c86a79315ec2be8c56a7732edc1fc8c8ea76f0fcca7853a3a64e15dc63a539f90161fb29c7cb39271b1754595538396720fd45925379ac8232229b0c3f518654d460b8817900594cd64158825191d4cc659c83f916154cbe62c83f917514c9e74a856f0b122cba991cb3702d22eda54ec809153931e663c8c870ad631d263cc57d0ace31e298cc17702de)))) (q (q (ReplayFast.packedGroup 6 0x31e204bc3c103920a0498a8889225a025c1b594aa812f44b41e08281064a072c0c893151112025cb7782e3145619ecbc69674812f44b41e09809039205dc14082e3052e29e404b832503960644b59832b11124bf419781170a2613fc0a584c509a217bc1b4835b242e0f9c67b857b2c0160261e096eea25b0f041408325039205dc0e58191262a22242868505225a4a747998c78a25b0a044b6912d2535056ea5c815b2a1d601e41b96caafeb19d423f542fa85e5fd28c3c0b52ee542d685a91870a8a45f2bf3cbd32fcd57163e887dd2b89601614b807900595f9e64485df1765485e90b92292fce451ac01d1ed14124382c00c6592b055ffe06584ccae5f0ab4036972f26da28aa617cc3f175a0fcc617521586ae4852bfec39d187d0d2e956834aa883201ca2057eb99ee4d6ca8855f3abe63efab82c253280141e63269078a53b4a74bf582e28b5316a49fd56cdae0a137491c5221a7760c84ae396cca0d741ac9105205a40a41ec84b84df21254816902924709c2498a902c4e509c6490a371c8090ffe1b8a831d20521c607fc831512da25a0b8abfdc6450f2226b2a55d5fb237f4eec17145af8d6226ba181d4ab26960c0c3dc85ae86970d2c31e50798dca560c8df4fb9892e122c7dc4ae58dea334a1eac3d520f12ad61ea8ab504da2b920afc25b02be359a55ac3d520f22d82135cab504d62f9ab91c26d2e455fe688a84e3205d5fde85b84e320412a5e8078a97200d5fd6807900709ba3e3ab94c2dd06c21d7c3f287d10fba195439983bb059a0b7c19997292ed25722b94c01f149e10a4bfa86bf2e515fd6217863d0cf212b283cc27520f13b7e079804b1dbd5c265299708afe7142c37357f18e1a1462b35c0fd02062b3a6abd5612cd52d766ab8b1096972d2c5ae45438a8647aabf7c88925fa033aa03d4072f5535162fc85fd0bfe3512bf6c603058914e63c88538870b060c1c250a58a7a4292bf5c67d09595fa631695010b6d16762ce93f69247248c4d14df5849a096c6fa81c6af1b20f43cf57558e5e3b12663c3f7198d5cce89f853d228939163228e450d155c6eb8d90e6963f5a9458f817aaa13035403f8b9c996b2a6431d4107820e205a64acc95196951e67459732a89f036cbaa43e58dae51e2064c0c907c950ee2509508a61f1e04bc642f9907a2a32085c10b05f11ede08987b682a30a6c0a843db87b6007a985d30f2925486e133930a8aa719242a94a9d90222a7286fc6c32875085610a90dea29b1f8490d475385361d4a394c64f0e5133e60618cf88d1f122c3474aa58caa2a92650c26f289d1bc6197914c8ddf1bbc37888a080f7127c03d4c95874232825a0cb4119295be6129825b2df1080682c82030402408abf3d6131ffd2d3e01d8b4eafcb0af419057e381ce096ca3d57df859a571c19951e1aace10ba82cd0d723c207fc82c57d998ca5f4e2c28b2a8ab7156c13157cfaaba03cc9a7834c84e30ccc166972884d709c413557cd85720cca050c2b92b69026e050809b00595c2e400970aaf871464bddc49f09fd594613a9650af6f0b44bd5d39705895e9e1c8838f2dc72004b7157a5895a1404240579fa5ee0e3abcccab101b20e5a94ed29d0395578625395e0af1f1294171578d88e21572bc0ce7511ed087610e851caef70a140aa5775850a0712774c49b28b934d62e38d34843b126c7744211843a084433b560f802a583aa21c06f0942510abb8d6a519e650e2bb7c27f04595dae07e87ceae67007cab08aa2abd301844d497330c27184caf48860aed309343084b658b0a2d9255bc56b156d5d9e0398114947f1f443ee8a3eaec305e43759738aeab2a14ba147f58fea4d8aba8c6f315fd292e0bc8a4aae8b209c38e4bf98eaa2fe2969c3512f710bb61e882ec9f3b00dc0208f9c9e375ce4ae14bcb9e363d2c32a979b2d0a13fa268c4d125a517562ea8bcaae870954126822caaff031cabf55998a025662ba0c067113d359e0868d66ae7f055452355978a2e5b2c28952b7a56e565ab9dc7e51c4132c675e8cb0ae73087c109826297f34d942d1924d17f15be606786ea994b334467a83f317f5235e059811711ad11be23784fd09ea32925fcc75526b9170e2ed85dd0b862fe29bbd3772df15c9e4009726ae574af45cd52d3a5a6170c2ee8bf6ae53571c28c572790122044796572388425f4ab8ec0d9023d4dde9bb871aae37409426b90eaa5634ac4af5570b9012204440a8f2ca9ef17444cf4dfb9bf653dab84c6750c7949b68a3909f03fe40d2684cd0924d95c1626b84e324bd5c0e6398c3f07ea30ba76fc21b1dbd421e2a284d509c6421a45fc8bf201e13947c745b7953e16dab80c35905c55bf624193c8adf72b5406c8bb2ade70fe497d51cb97a6472c69d46a58e720b8c35296ef86d60722b75cc43190e0e7461056e5898617bab6fc041006e3e92b6ec00104c6018c086802cac9b31942b58c5c9ee310948ae93d09c1b05d47064b51818a2d42719d64d1ee1273651e93cc909b213462546a58e725b74352958f0ef2575a352c6a5139a5b74285832d05625992534ca69127111e623c847b0c5638cab4dd5b5172148f66ec879e93b71d9491e49cd8e661ce4b4d87390d4a0cbc4e685070a16276c885961d0c1e0b8c1b596df109a4c7c1b3822c93b71ce4b6e832f05c6013483f80f10186563c32e923c939b) (q (ReplayFast.packedGroup 6 0xb44352476180562c2c5d484f30ec22eca37ec02b161613cc5d9850b17521bf43b0d5a9079a1c262c08bb68dfb13cc5d9850b175218de2b48bae89e700ac58580a5157a09d4304857d0ace15ec5db8baf17521de454081932f6611845d680ff0ec62ee4bf384f30de62ed41e2975a805700acc0f459781fa1bd4555402b805615b45d7402b80560c8c2cb8bb50b062ea44fc8585176e1bf441e8779005610a42178a951772143455e8501175a09b40d08ba72c7e5b0c2cac337175500ae2cb8bb50b0a2edc2c18ba90a1a2af42808bad0de603fc2ff826d0ef227ec5d0842100562e9c417894307320edc4ae947514ea56b4b838ba311ee01fc04286410d62060c4978247251202dc31b402b8dfa14045d6850d157a1de441e89f908463ddc2178bab152a2ee436888210b2a4c444c68461005615742d18bb08d2352b4a2e45978b0a2edc3bc883d065e2af4136850b175202242838bad0472165c308824b012a11844da887912521c2211cc32f157a1bf421782390846470c5d08ba708c226f22cbc32f01e62eac28386fd0a161de441e880f1c16147cb3386210d223cdc9a197ad05ba50ba28fc7a10b720cbc55e8507175a2eac28f85a3176212c42cb899d12891c269eb832717410cde37983368e0b1bd4c0d46ff90be2e8237ec6fd17521c145db86ff0b1a2c2a37fc705176e1bf45d485870aea2ecc5d786ff2d622ed237fc705176e1bf45d486ed102238944c6892f0e122af43b08b0b303a15d437f92888ec31c2455e8705176e1bb437e8ba91c4a2634440808904da2aac4da80fd2de11c263828bb70dfa2ea434186ed014a2c2c1958ba704de0e844f147058dfa1cac54180a50a2e2a0c052872b1006204438687050f3e0f2c19947058e122a0c5d584f70e0a0294079872b0dfa488cbd682e1285d1c263b08bb3150613dcb6d870929e627e403e83cd28523e84444941f0c9e29fc2db85f295072c2c37e858317511d8637e857b17511bfe5d7846128b51bf6401881113f259a43b08bb50dfa1bfc2858bb315062edcbad839907960064c11899f174d2a0e3b08bb50a1615f45d94761acd2200cc138bb3050a4dac38888110ec260842f28193267e2a0ca6194b08ec359a45d587110ec2209ca268bad014a2af44088bb9304a1b44a2d84612621609e388857d0ec160963889821b0421d82c11c5b926d65f9ac10c56b175d59a658585852cd15b4e07f826d07425b4caf7d70711ee220449795ef02415a66b4c895cacd32c2cc0f850b0ec32edc3538760a89b2044a2696688ec32edc40188110ec20f143cf4761976a2edc40889f91616607c286978d157a1d845dc982117551d863ad8761149e0f24199582184da0e6437686d12e0e0f245d3581f8afe2ecab34cbaf09da14045d9981f176e15ccb348b0ab03f162cc0ecbad10222c2cc0f981d1765607e28096db175215d45d7581d8b0e2ea4a268571175d5bc65d0870d17592e9636888210e3a5bc427347cb87e21f2c2018ba4b0370c8c5d051c58d7a4712c0cc0a5172214345cd5469893e562212fc25f25dd4786a3491e0a8971ac41794bc78b762f1aa01c03d2896500aa19c6bd1c914b2ea6e92ca8cbf5a0432f4e9f9d3e33841378b7c9d3f09dca194da79b4e311270ccf5d1c32377a68ac0651b9a393468a8e9e9b4f02941978da71845533e60f94b3180149f6213806515725462532c64f14c947fe93e91ed0a7a47fa9cfc803273d46fea6791bea25319c424f9128b02f2014a6c58158bce5292c09d35726ba055c0e3581181322222a57c035295d603e16386a496f32de46fd52d386ba4b4ac06c27130171ccca6856b380d20452138d6b30caa0eec399958304e15ace32a980d2e52142cbf996ff2b06602c41b87e52d65603632a801f0e66602c19983c1078660343af88370fca1f445278611049a36b435f8f2d1721603639983c31c41602e1df973b1eed602623a8562a023124c808415f84aa057a808c48520215aceb598610afd70f0ca49571fa79a5e14a5256b781e6594eb29851cad6709346d6515784ce03641024fb99f72455c7de5693a7ae5c7ca045679811e4d4ca235329990a303c9959328ac53029486650a79f7a06ac85355f18a1214344e055df87865432548c4af15215436a7180a52ca9538e28680a52ce152ae0528b90a8af17745da52998a1a4a6207acc57183630ec07a8b28a617123492b5157891a455a90bd679188944b6a718c48a0f350bc0d58cba994f11040309628968f329c5b6818b168d3a967c480511fc91d462ab86790ea21e1a67bd5df0d152b9652a81c6814b029404b867b82ea5a4a289c40d2d6d13461e081a6874b0b7c0e44281831a515a0ecc3070d9e280c085863a812f04dc140809704ba0f040e54097826e04d41e081c9012e5434140931511120b640ec849f29550766268809707820cac14081cb031a4c5444481c9065e0d6c32793e102ee0da40ec80db0a2614241d297eb2cba1d8c41e94f30d2a18ec3ca85f30d8216da1d2c2d906561a0419783a50d0219ea289c3c1039205dc140836901b629e4197809709a24bf4289930b0d2a18ec4dd84c709fd0e96af892c10c920e920ecc1d920f10e966da926f115a23841408325262a0684197965d19821e241d28569181a31dc5728bae8cf731345d48c551d4a30ea268c097078214343538281262a) (ReplayFast.packedGroup 6 0x125c0d895a6975b04dc7e84bab81160b448b24ba781160b3c8b2408b826e045c7e880352bbe465404591a1175a2e8a045c03500be2e9c45788690362022a5d3cba717552eb643188a907f52eae32d845b209e4e749e191ae975307f40154ba7806a06c4252849b235a5fec8d34435866610d41714ba589da145a5d1c4930a512e8602295d0935301842cf46138aa201844d48613011d289e322948f091e289a5cec645144e38aa5abc645091e2c2e03094ae957b123ca994a95814a03ca541c22512c129fe16b82d5301d27ee16a82d7058e27e64b686a493ab02cc946887312f6537c07283f70939270679697f4933b5efc5cd498f89ea12b24c1c02d057e0d320b6c16d27d925163ef87d3146a57523c9c82b0f25244e89a84d52279203e3248b568faf17f42fd8d288f97143419947a985760cca3d0c33306330c641714295852a0ccc1638cf0829b0534093476190222064a5f939e8eb30b5cc0747238076542c15347178de65b4a384c25b2c411c161e383328dff011c0e346fd840600aa36ec50d2ca908ce117835d04651a660bc80568c6f57641994595ab6a2e6a292c55f1735147e1638135066655746b844f38fca4bc224cc4990a96429224cd1510a7e428222cc2df0f41111e41a864f0fa21b743918ef92ba908e6bc687651515021e4ef8ca8810302044b08239088e120cb3893db107a575cacb85170c1e021cbd68459012a126428844598ef220f424195970c1e206440582531ba615740cb851708b214dc24cc3252d1d11663078ddd0b421b9c09b8271a58250bc2468493245e13748394087abae120cb3893db088e08e441e95970c1e1de4138825b04ba10bc1ed80870ab90f6e2d18be8810f066c41e9469010d09c6aeb84832ce24f6c0408447047220f4acb860f012a270422c809513821c643bc8dd70be61f5c1ed4239888e0204241967127b6575c19780f3047220f413885e50e561de424c80950aba470c0cb83dc89331de4ba4845709325d1c4e383da89331c64721825d0fa619d21edd74709920f6c70c806487b71de43e9842e84e320f43bc86110496093c04a89c10e5610bc3d895450fa2265211cc081065e03cc38883db088e120cb3893db107a575c3bc82390c22092c12780950e32270424c872b04e112664e097492a8a5d1c374899484e320f4308824f085e1d5419785ab0f72265434c82711d8908e6aeb84832ce24f6c0408447107a1de42f984990e321574721819b0471126641e87790906168c395842f2386270422cc45100c9111e040802b09064f6c2848583155e111c2838b3901b2099c59a93e3136e2c9c1918b20888f120c9ed8507090659c49ed8509003e29fc24196712bae1de49ed883d0a120204079802b0b062abc06c94d108a2177400f8447092e10bc3d687af0d3a1f4c84944478ef2111c2178d6d290e0192223c01f0ef21ec43d687af2c5a11d400c40818b06020211cc671010f0f0c91e408189064f6cb38883d302a52a4a1595d70ef22ce459884510f46020404385070a122cd43738aaf0da22084223823929a210ba11ccb310bf61c3427d871d164258b42ae945d130610843d486250eb22c8c451845706ee4722043cb310b722cb4ba484b108ae019421786ed174a1cac59a408188a2120c9ed9671107a6054598942b167252a4aeb87791016203c0408b2d2e92382c25884571e6e48ec11c86d1200e2cd435182dd05f1020624196712bae020412d84fd01290206aeb84832ce21de49ed883d04fe605424c942b1672141c59a86d10a122abc373880f10162cc44eb89d529522fa427f84770102004caeb848327b609fc405880f2ce220f4c0a8be913aa52a4bd6976110a1020622884832ce2575c3bc80ad08b250e48078851248202bc04080872b720dac2928b9d20711266407880b031213d45f4855c888f1bb437a842f08522c8221ec6111082145a11cc4b1092e1c5c91c86a3166900ae0158b0b014a2af437e84f3176610f45da850b10822ea42238bb729e6141c5d68569175e0cb43bc8735174e08e4139851e888f13cc5d9843d176a142c24c443d887a2edc22384998b022ea2223c02b16161c44223443d975610f436894e8887b13cc5d9802b161610f45d3882f0932527438d8bad0d0214045d483cd0c6d12662798bb300562c2ca7985b9014a2af421e8ba704e62eac37e8987131a263c4898881124a23e44da86ff14d62eb41cc85011752114427384af1176118424c85690d020be45d7443d8e0a00ac585843d176e4b742798bb300562c2ca7985b907e22eac4ce8bb90da2208499c87cc887b1c440158b0b087a1a0c5d484478156111c4a2443d904e00ac58584f317661c444228bab050a1bf40528abd0e3e26344c28881125e25a408f8581175214049b58bad0b724e9425884dd176237745dc85950f9610f231bc2f90c6d1bf603e86fd0ec225145d48709128a2ea42798bb300562c2c1e695a90c6d25160158b0b09e62ecc14285952b52069c5d7856b176e1a9c799850127364a722cacbb9176a13cc5d9802b1616029455e8399078e2e9c13985010b2a2eb23b0c07d0dfa2ed4223c4f3176600ac5858285014a2af44a28399079a0f1c5db8ba70ad629ac5d788f70ec224bc6ee850117562ec42238bac933b1fa4a79494589e62ecc0158b0b2b522ebc2b58763176d1bf603e86fc8f43))) (q (ReplayFast.packedGroup 6 0x4884a298520935f04bcaf1921111aa468c0328e91059e120c25082dd22fa48c434d88a72556212ca25861f07a248fc5bc91c691ab04bcae846d386762ecc26a94ff201a00d403288530c921abc93788a711564aac425890712f61b4c58590fd029a05ec1b4835b014a48448e39785018223548d189af247d2c2e369833b0c922ecc26a94ff201a00d493788ab12f6229c483884b25562ecc26a94ff201a214c19d86490a7e48fc09a88d5a3aa019435780ef2ac202bc05f80c127c2432c29091a30a9e168c30782f129ce0c1c0ce8559221248c48be848d25dd1b4e19d864917661354a7f900d006a49bc457873710a61abc0f88227044208ac87e9211026a57448d180b91bca471c03281ab0a7e05ac91f813b0a6a37ec1a9819d28ba2de451e98048a431abc2fa85ef0f7e164436984c10e221482460c1ab1615214e5d984d509b2490c26e94ff21250cee5d984d509b20cec921896d22bd0cee5d984d5220e454c19d836b21f90cee5d984d509ba41ecb189211230a41fc8d182d523de0d648e3814107a22594460885306760dc446a518589aa137409a907aa20f2ecc26e94ff211725b481e4bb38d9a2ecc84596cd220e25b48ad5107a20e2ecc84586cd2d9a19248fd94872f5a4054241849b0eb2018492451079766422c36696cd27362ecc84586cd2d9a25b43668bb321165b348ad86492f5a441c8ad9487202a06ac2418857059a4612910d1d5014a558486593e10b46025c126860f0a3a16fc380924d09fd025e0c98a3d012d475630687df0be93d66395851c976753fc91c84df24b62ecc2a5910697673d640258227176605ec0a6c14f029a55825d9c22715292a66052832f2911298654c8a60804b00945d94293888a0a4a106c6490419430e3239634974700dc5d14edf8bd63b7a6f1c5eb1bc520362f5880c9d8f12848614329a87e0ca20b6c18d02d9116617084588e1320443844407880e3b1a3c0c78130112d5622792ca956b0434ba943d5956a18241ea40c982b20322085c707021503b602580ed043617ac5aa51c384ee18245e280a52ca146b621495589ac34be46b04bcbaf465dc250dca1b179527feac4923c87c7108c1f14097812e27fa4e6c5eb13991b7e41a86de83cb036c0f251a7a56239ba8cfd0332dea416a830c7e70fca43ba530c77b14c1416641e879f14b6467a502d3530b3d1a7e34f8a0495670994133826915650806100905920c207f48704e338d7e4fc471947cb893e146497e84fe8d771a9c39782d905c21aec211842700da534408b80a5169236147269495094a019235dc72f0c9a59f4ac186bb0f960c943db947b2fc6093440091a68f971aec39786a705c21f2c8d68333235f4bd486651ad8d4e58a235dc7dd0e5e54bc35392230d761934b3e84b5085e1e1c8d6872f0f961a9c17091af262e43328d7d62906651f2eb2487caa35b0b44397864d2cfa560c19287b7064209348d3c5192d1a18428cac0a50a39463e35c870e9a7f195c6184ce7805e03b49334ce399c620bc4128d3e99c7338c4108ce6a2cb4c64a315151a6863e843655135825a12ea6dfcdbf0b4218cc0c485372a3a201288fc04d2529430e27a95b28b9b04dc28b420d89ba02d49ce820d0d5e137439185cd276926b63c881b113594296061801f008a51e47488a311e3141ce0308035295e49bca8d88a70af25de23acc1b1295d147e02284ba865301341b089610cb20ca416a87592cfa561c28f504f809a4b8a79fc035054a22a442786450cd2125479f858510ad1bde27a86f68f1f1e3c9664fd1aca621323f1c65729890f7635e85a12b3648dc011853707ba18943f1873129e93b260308ec929ad1596b23957109fe20242b24e9195ba3a44034806b1e313de606c8ac48ea74b243a995b49e9308d40154eaba776571cb9a922085270a4c7554f37a72a0e42762c199071d0bbe1e882ee9c87089c4b045eb86d617aa552c64b09263bca351c2e108b253422f5ce430bd61a8caa945eb86d23b14721825d049e3d2406d825d1032201c12b88151e6e17ac2b091d52f5e530cb368aa528813cde403824f17362e44308850d2b713b1616f8e4386ca390c03682ad05c602a405594d12996142cb2a4e4380da0ab470c836505c5386609692d501e605d4ae04dd3aa8e3dfa6d3c32f1b4d185e24b861b0c2e55221fec821105e0ff251fd42b2809111e32a8447147d33c614383db2d95026e13c80a5003e324c92e809b26791e7667881750f3a34a617081c899e309e40ba83cd03924d0cba69485130702945d040c5814a4bf406296b28ab70c4c17143878ab610ba0aac1552b42260c1c38a3c9497292c96f4ca983ce14da0e0c6bd03812ee61328269164d107e20f841b18312ede14d9529019a3de25dacba705ea0d0c408880b2d0d1e0e3b38782976718f4527810a972f204440488010022005404347ab9f022d422cdc41d0b8e1eac2fd859a897f4e744578875114e241c01d86af016a12fc9da80e50b222e5a5d7d7270ab92eb6126825b038d01fe005807f110d2e9e011801305ea35c2173d2f720560e52045cbad0116447c1b582e72bbe4652173d0c3174e459402f808b223e045caad8861251e23441ac918f06e205041734bab89c65b025d3c08b058e447a045cba701160b348b24ba7a32a2eac8d68ba7175e3f425d8c1d727752ebe01a8645022e) (q (ReplayFast.packedGroup 6 0x213c34586890f121c4436a94d10d46045cb7646d580ca022c03682dd2b5e3bc2053c08b00ca109421480a70d561ac417f8e4703f712444e740a780ca138c01e808b0c86029c4be89032b6d029e032808b0c86138c21284232b9a1b62045c00500ca3dfc6e9864703f639b4021926f115625ec05386d50e22022c09b94d0814f3dfc032916709c6029a045c00503f636a40328e6d011603820fdc0051e0e093c12b8a7f29a204d46f8836b045a2ea471c40e19b9e029e2f581da800b0b6416f80a700ca01b421384231c9a0b846bc80052c122e8c2498861193a212c947849f1cb257ac30f83711cc1001607086a7014e0b846bc82df1c9a00147278065084a108c3b181b109262d4c5ac83f516e9029e927829d1b9e0b7c32780a700ca01b415682e10d4a36141fd88a7115a4a3c47081fb0d46120c84d86a90ce2364caf583711b0653e4a9c8d9d0a8a35ca351c9cf2dea36bc270973b1b4507ee0328789220e151c29e81fb1ae6368c6ce96f52986135c2d08d968c371af43c541fb80da441c2c18d7303f60d6c6c14553828205aa053c065014e5f5a070c0a50d45029e03680650c9611447038ef28117138cbeb4005a49e1a04032842508520fc4553816105b20d5467280430c960b7c170808b24de1b3445388af251e234443a86a3022e02946e784e3139e580c07080af05fa345405380051b010ace1338552814f138c325804324de22bc43a8e9d014e2a3c1338e7e800b01b402f842708460dc4a3582b30c32186c37c8e37067e00340028b4f0112334c5a2455389c64b44ad194df151e12742ef8821004e526c98140a78c96010c93788af09c621d445392ab1d3a154ca6f9451151d022e032924f154e339422c8bc10c96010c93788a725560d541f8868100da097412784270852108c6f5864d1c661a8c08b9103014e022c6b68dc91b8a37346ef96d506e2369c4c081af0cbe3062045c1170c96010c93788af10ea3d4cb018d17011537ae2498dae97835bd46dd82e105be2f026ddc7e70dcd2f06325835500da109c2118df71da636bc6f5951910ae3bcc11483710342045c06c97990d4e2f02672c2e105b201949278dbb1bfa3394703c1170d4537f627084e31cce39c439c80a699cb01b416c8d7900be00f421284291bfa4fc4a938e711cba5b04bac8483091213b46728e589bfb0b6401e806d1af2391c73f82df10e239344318ba2954f2a9c16c81db05c20b7c032806d1bfa35e4726805f0352381c738864709c6124c3e34e0780da0b8416c8d7900be0b7c7268dfd1df6076c927953f00ca10fc12e824f085238cc3518e47022e227c430955a954f0b640ed845900ca097412784290c960a9c4578875154e193471986a3022e029c88194252c06345c7564aa780ca192c16c81db054e22bc43a924f05c254fc16f83f10d0210942148e3f154e381c17e952d0d4538fe325806d2a32138c6d78e3f00be1144a9a4aa78c960a9c455897b115e21d445392ab087e01b45478aa71b5e38fc02f8167113d2a9eb0295a329be2a9c37a87a51042177c38f93372681381e8838e069a2b0194a8c8d14a49f03442f582d903b52fd62b6858517e949363e987df0c054926459879ea47b0c84ae39714a47720bc9ec522f9cfe0384058830ea30b125c2cf48bdabee22f48c240ef818613d407785bf2faa132a906c4f5261947ee26e92d6a3ab1684abe518587a202e4a2549b1892a26c27a1c2692add07760ee85ad1e8649ca883c54b00c9440e35e9580a117123c03096789bcb55f4bdc934a8c0f11043034bb398e621b460a4b0bac3a50bc0d48cba935f175c01543e3ad420f8a46ac14b14924834b508709085d214e05287208da7199c245868a8c4f18f45208a530fd9188e23384e5042e4e6c311862724a64a4400a94d90a7e493a313c5c1042d188e2e0910288cf119c84545afa93e4a6c009801529a9148632485ae88cf085c233902f0b82420c32494870a4201847cc45218b82420c29084af290e4e84b928f990c46120c01a926f114e4aac425846525de11a427686190dae133482880af10da0bc2290c54f0aa2423c9ae86252741119e32482170b82420ca438f9900c212340d594ae863f01842468466842f2ecc26a84dd022a41ec19d8649042e4e6c8174217af5a521c241849b1f322304841411597661354a7f8217009643f408a853f247d04565d984d50676214ca7f82170096011400a802f002204d400990fd201a192493788af0e6e1abc46a88ab12f621a44538907035605ac0f881150bea14843df8009101e189c2cf4115a1fa403493788af0e6e06ac0b581f123aa4f848658869114e234430785e5296204548f7835306be1b4c90883bb118d04562d185a500ca216c91885590aae375c131842f248a120c08a8529063e45f246ac8af10d2229c4838065001a002c0a18141247e471c86583530b22168c8f784c12a6a13b424185bf0c1a216c23e92308da7471c1e783410e8e48fc86595e32f71085e5d984d5067653fc03288530c921abc369812f003e23548d180b92bc6484458581f1044e085c11090fd0cee00fc6f289af24de471c0d088a7115e1d3c9558737289605ac1e7813b069a00b405e8e00961704bcaf192110c9223548d180b900ca1abcab089af1bc643f401f8de524de471c45388ab0e9e4aac483897b289614fc1e7923f069a) (ReplayFast.packedGroup 6 0x43aa2f5c8a9109e22bc43488a71096109c84f845d1f4a00d418290f30c920c24873849b06a243a2291c45d1f4a109c84f830921ce170451390e888d3013c25d445d8612521c8734427861225b48734309884e3e9416784271f4a0b5c00290ad084e3e9421f8429060a43cc84f85eb08ba43a4033866b061243c44e79025008a5bd426f84d52ba243bc87590bd07f6229c425873f1b7e11a429190ec88bb109c7d2845d084e3e9425085eb213e010c856830521e6191c21489cf204a011416e90d70c26115426a80ef21d5184e18290f30c8e23fc4278bfe8613109c18445eb884e3e94248845d85c243c2213c45d213e184c2f5830521e6187481284e308ba109c84f461d88ba427c18290f30c3a117484f82d921e20b1c8568e9925651876afb861c8bd717ac878461da23e43aa2f5c45d05b2427a22ec00509260c1487997d70a7a273c26f84d521da40948778dbf21d510a62148117060a43cc09b81351f4a4094271803109ba139487390eb21de17042d790e921da117487885510365117618290f3085204d481284e30ca2439a214c45d21ce04dc7d285eb0c2604d4812830521e6045c2144613892a0b6487845eb826e3e9422e90e709260c148798135204a427c22e89cf21cd117608b830521e604dc09a8fa5204a00c422e8483094a126c87890e90c8201844d690d705aa4ba484f445d826a409409b8fa500620cac0528117060a43cc22e8b2b0c7e30f484f826f27564e744778325115e4c7460488750dea48ba22ec32f18c510a616390ad00be2eaa211c0350c250c162118fa50762108c7d2812d060a5c6c212c65522050c162118fa5084a409418290f1085211748738733026e14e62488fd08853108c7d282d7213e120c05192a92dea439a212c4231f4a04b609687330dce03ccb5b97e128560b74167934f09421464ac386368847108c812943f21ce0c148788423204a1ccc09a86e701e60ca4b5b942b213e1464276948f114e212ca8290e909ea11b4b08972d2a95108e18290f1084a439c211909f0cb20344881971b084f0b5416390d72c5e42b2212c42312da427a211c031060a43c432284231e56229c45788a9109621a4427865706a243a424d845688470c1487890e7092a0ff4877841989c25bd21fec7332d190d46a6b954d0af2511a19ec5c10b5e43a475990ec860b1f8c873872f0c9a440c87582e105a20b64373830509a64182184c2e11f490c167d290ad0926427c3258fa500be1f1c16f81b121ad0bb606d877b1dea2b9c16087650eba41d20e1c09903850ace328961c85470014bbd960e84c304548b1425d8132027c708424f8be6265203dc4ab00f5076e38197f080db085c923400580da5eb400241a9992a2d2c5c340e18c92215a053c96d05c501b6002896d000a129c252806d055a0b8c1e180a7102a001424d825d0ac660645cd850b29a1029e00284a707825822047cab3157e2d72045c099013e00b2032c64b007a49bc45784e3115625ec43a88a72556580c1598a8e800b00140458065220e0da471c406580ca0d7c0454065814e03840ed80a701c23934032808f03f63bc2047c0e1011e0c12070c0a70d460bb405380e100ca01b42128429049e09842718f5d2a4e3ae40d482a284c300f403682578cd214e2127c03d00da19a473884e30a7107d63168ec6835322a442795ae8177190ca2240a786ce022a047c08b06ce0014036807d01160ab41af82e28117001403682ad014e093c03e82e3000a022c05393f1049e01b4032881904c2108c0478e6d0e6636b408b8aa4811f022c36680a727e2095c002824f00da017c0328037017610fc40c82610832108c24a833d1ad2393c72380b30e6636b408b80a5011e56fc0d48ee510c22194184830b251e227c43997452922061c06e898d177207d4123433d80da125402f92e9022e603212bc0a701c1093e04593f1049e095c182c2ed1b09076e0ed85eb1b990bb609b980a84af001404593f1049e095c05386cd00ca01b42128419084e0b7466c8d871af2358c6c082a5114e22b495588eb060a17ac1a88d6d1b0602cc1e882ed182e0bcc185873306ee1acc61a83fd28350c160538d791b0e022c9f88d81000a02ec0ed8d7311ae602a12bcda905ba3bba127c0a7000a02ec032824f1e0e39b4021926f114e234412b80051ece019212bceb5073201b4768830506e20f4430e833c849f093c08b980b0115093e053800500ca0e6412782570d460e6440388150f3e1e4424880ab15e51a8e002955684af109c2118f72849f0e6403682ad026e0b8a053c08b000a019416b82d514fe534408b80a5014d06a602f80370c8619a424a8cf6814f4fc432c806d084a109c053824f1e0e3ad4777836b06b238e476881a906e20f445a1424f80da017c01b84270846190c33484952bba023c43586e5096a25cc35e868b0f122ae477083d309a63baa053c06d084a109c6c38d851b020d646c183712ad9022e12782570116029c16b82d514fe53443518d870daa03441b5822d175235ca36ac6a3026a35b2351c0a5022e01b433480650c86108c01b805f092a5774047886b12e61a2c3c4813524f9029e07080650116190c0028425085200f40538f0b1c9e138c15289cf11563d444bd813729a21c4496892d71d42549c77f40a780ca022c0538e7109220194045864300da19a401e82a51152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135425c4a59806a4222464c5ff1e4255ec48f43e3a67e516c142883d12fa53ca002c5ff19b617e4670850119ae00142c18b5a800b17fc66d85fb19be17f466e85f919c229640b98285032600141e082812b52027c04c802d1ace079c30e96a285ff0bfc1f188c90c5618cc0c8925895cb48b48a791b295473e147db84e31f7d0cee19d960694e344c4271913c94073fa4b7a8fb2938b04d4b5b470d9b2214c237fca6b2d2e4a2233dc2732e6105ce0ba84d10cf60b7413c817304b627120b9c67b0dfe2a8c53882e11b4e029438680452ba208ac45a8173059e145c39983270e5633646cb959504f2071c0c885e710e616e43f78ae52cba029400f8a031ae7454431d4ae59896508c6288c07189a1e749d14a718e1a029428b867b0dfe2a8c0b98279038e365c38695950322179c4398da7285607c438888410e561ce439982d7013e0b3c1938d73168a29c4355956b0f123d940d087ef10a21264a6e926f115e22b4454873711c2213c1d18e7915ca1a3485a837100a2415a538c0a5003e132417f8a709ae719ec37f8aa302e609e40e382530812324a386c67b013e1bfc551867b04f205cc0e3818d014a007c016850703221834bab8d73059e0ccc386832105ea22ca6b9c6ff0c1a5d5c551867b0a0e09e40b981c71b2e50ac05282d705c20b3c1b68d73081218da6b9ce0929b61e7c3164ae5a576114487a848b21f92a8e052801f0022006c0c78b4b1d0d1bfe33d80990cf609e4052843d1b5e2b94308880323ae3ddc00f86ff02e6071c128818d008a2a8c01684ff018235ca0b9c0a5003e05cc0da861295cb09e4052801f04b601a40868ae49b5f0b7433d4da9814a007c04f80990c25369ea1e867a9b475a240484d9d9b3a12448084d9d9b3a1234245900c9b3b58ac9184d9782ea36ca6c9c3c907d11a7634e93428dff064c13c86130dfe4c526c3d26909593616000958893cb064c2af89e509fd33ae0c9828509ea13e40ad81308a5f00b42978cea954b098c3d88aa491af20849e341978ef21c34922846d1176065c46b97d0888f1f9c06d84469b0719249d8926e8cff505433f86269b030c6c199470b8e160cca6bcd48f223535ce75583328e171c2cbf24d6d86660ea4bf14d69805609a41338ac885d7523c01a82ea812f4dacae04005800a025a6b1c0052441345e00292488c4f001431348d5800a235268ac0051b7d06e600281b8829b00140a64cf7800a5682678c00519e10f7600283dc99cb001493f4387800a0e1a525c00514951eae00287aa99b300148524155800a0552223c005088d32c60028e90992b00147184211800a08425a8c00516a10f6e00283da928b00144a249c1800a2702279c00509e52ebe0028bae863b001418e4bc7800a2f1a612c00523c130660028f6097f30014bfa4be9800a605a5e0c0052b892ee60029708975700149784b5d800a4a0258fc005163d2d4e0028f1a969f00145fc4b4b800a5ce25a2c0052e7d2d0e0028cb08dbf001436f4af3800a3c62573c0052db92b8e002915c957f0014afd4ab3800a56ea363c0050d8d133e00284ce8447001411146e3800a1b8a553c0052a3d1b0600286c0954b0014aa24a53800a3f5a528c0051e8929260028be8948f001486f4a45800a3cb251ec005259d28d60029282945f00148a64a2b800a44aa23ec00508f9284e00291088f2f00143cb49ef800a3be24c8c0051e0525f60028dd69293001476648ff800a3092093c005024d1ca6002872880c700140314001800a000233ac0050ce923a60028a5291af001452848c9800a2922459c005148d21ce0028a4490cb001451e4815800a28d2402c005145d19de0028a2a8c0b00149524601800a26422ddc0051165164e00288048a1f001433b442f800a18121f0c0050c010c0600285ba853300142874263800a10ba098c00504c5041e002820f26a2086c00040c9800a0a6440a80c10602164c2ad82e31aca0bf431583e105da0b1403a80c903c2041a064cd650c565a9c09880c906d90f866b2862b01820bf4509956707c2102409889df026a2522098c005058a28ac0988e8a90c32ce42bf8c888b2704d483f430185320304316956b1d520c042ad82a906ce27bc0f085928533001414c88610d8e1e6434e8a35062e3592430d7af2ad6030475483012bb60c940794819a3ba14f48ef4815818202940798279053203c4022921c8eab0014b478754900f2cdc3418b348e7f09b49f343b983220ee49c8873f05064b741aa88c88e7f0ac439f47c784f2232239fc3b9014a5f32381c2730de603fcaf78a6a8df3564c1b994370dab00ac9db912c8d67099c1348b5b014a2b8a351c75f0ece18f232bc6a7151918760028b512505184e00282791d8117ae00281c9013e4a0a23cc4f508f1148e54d8f7c82d705040fe816a88bb00fc4744429800a19343cc87950d2a294c00c91bc884f3a5c95e9394867b485420b4309861212342428ff68613482c2498ff8860b0c2487383050ca243c2182c427213e0c248738429060a43cc22e8fa5067a43bc3099025273a083445385eb21d6212c2e0852321d21c445d295048c27109c84f845d1f4a00d4184861321cd0cf6213909f08ba3e9401a830921ce0cf48128613854a17ac9f2433d8612439c213909f08ba3e9401a830521e619249ce88a7115e22ac425890710ea25ec2f58eb1067a) (ReplayFast.packedGroup 6 0x26c2d2865d1a32343c5368d03089314fc78e874d0b4237ac797865507a6297422480948cbb17ec2f3817316de06b42c28edd0786346a2d2c5ff0bf61694307860d0bce343427d84fd0a7e292478e45a58bfe17ec2fc8d191a1e29b468181e309ea13ec23a84fd1bd626447978b71292619540d68a9f0f2e3b7204dc00f0d7e17fc2fc8f230136169468784f51e2e136c68145a5801e3c8c1cf86bf0bfe17ec13f822f03c6343427a8d0105d7136c78b409b801e3c8c1cf86bf0bfe17ec04d942b04fe08bc12a81e31a1a141c6808a1b09ca3cba04dc00f1e220e7ca3286bf0bfe17ec2fc8d191a1e29b4a8981e301361954327865d1e5e3ca472a978b2739026e3c08aa0801f0e7c2ff85fb0bfa17e432d800f013616e42d2886f05d634646878d1314da544c0f18aa114ba08bc23a94f085d716e4a32823509360baa437c00f28ca17fc2fd85fd04fe08bc0f197ad09361404a5294b71a85169600785b90b4a09fc117931f0a025eb22d2c00f0cb6115c2e085b928ca08d4175c65b02ca157c04a84152a0105962dc823507e21afc3fd85fb0bfa17e46a98d2b1a8a078c27285030a0a08bc6aa8b0304fa5cdc677409b873e003c32d85fd0bf20bacbd6865112da4a44a43849b24ce004c00a801710de169448684af135234fc5c689231a5635146ac809b0a06059472049238a02179c265409b873e1fdc3f985fd0bf2026c6ac83f10f92248c5494b8d975e5f44ab54a938bfa17e46958d4509ce140c0b2c6d11aa9026e35f85fd0bf249e404d8cbf0abe2e345818d2b1a8a2a4c6ac81650a0654246aa86d11b6126a63df942b18f924362fd85fd0bf224343f49611285649e42af8d52921b17fc2fd85fd121a1da4ab5874b175e55ccab88db6921b17fc2fd85fd2fa224346db85ec921b55c41e193428b4b4a4400b80152f5a126c32d86510bfe17e486593e10b5e16942f385e92fd2025412d9279257e13fc636486f8cb617f42fc8dff1cb635ec0d58e390a7e2434731893b219616bc2d2858f0bd21e24bf442eb801e07c435f82351c6a0bac1b38e6885d700e4175886f1eaa13747bd87331b7521be32d8c911b4a17047a08e39122222c4a4786511ee90bae32d8c911b4a02347aa85c11e8238e448888b1291e3dd42528c4a811b5df44379502801f003cbd684a50936196c648896d24ce36f4252849b011a0bac4d48f4703561914a57807f2c3d26a671c891110d626a2175c96d0936396c71c80610356380c48841678a923dea046c96d094a126c32d8c911b5635ec6ca94fd122222c42e5400f8d7e5eb4252849b0cb63244175896d24ce36f40fe800f1b5635ec6ca8d8929fa1fa448885f511625fcc9ce8db0801f07f49488017002a16e432d853f001e3cec77e85af21964f842d287e92fd217d43bc835f2f19003e0d5853f088238e403081671222242c4358919011a0364069977d001e0a346e742eb894a126c32d8c910d7e25b46de81ff1cd236947a08f7503560baa6decd751c4638ec6ff864520e536de2808d429773136cbbe439f8d7e2ee46de839f1c6617fc2fd85f91b6e3cbc6288c53189a17942838b189b7b2ee435f839f1c663c8c6db8f2f09ca312a6dbc5ff0bf2314c62685090a0e3f425dcc6bf073e38cc2508dd31b1e24fe2fe85f906ca0dac76e8e550f2206c4a47893f0b1d0e7e1cf89c7a7363c42452c5fb0bf2080c3e285e2873f4e6c1cf864f1ade24444588bb91e5e271c3968f170d7a53d43c587d10fce1f7406d85bb114a5e6c95b84f713dd35be5708e391b892ee69cd87c385b237c21cfd39b0bfe3ca433394fd1222212c43588b112d62ee479786410f86363c018948f1caa0b1c16a95370d163a0476e839f234d2ee69cd8f2929fa19544e391031e2d271e48589190bfe17ec05a977d0982136c35589c71e45226e28e8517285613dc5228bd88f873ca4a7e89111162190416b8dd68d7f226c6db86bf2736375235fc5471bda14f46f386bf1bb6226c6db836901b62ee448f88b106d636f235fc89b1b6e35bc48589190a8e14f46f68de706d21d3406d87c31bc212e4bcb8df91b8e19543f283d30d7e52d41b297549adf12145708cd729fa37046f98d6e9773226c6db941f0e9a530c2ab87c30b46378425c97971bf2371c32a87e517721cc4a5a4dbd87f636f26f9c2d31be514ae3a381490a55111e35e84472fb5226e2a58dd52f5a521c328896d0906126c6b792651be6376ca7e81ab11365532723ce0b0c1a098a71fc4a72e4938e62ff85fd2eed38ce24d97249b9b030c0608dcc9c6304d45074c7d8bf617e463e85e9191138466ba8e411c52335c26a800299b300dc0208d74996304bc658947919b205cc27c85be9c13378cb364e07825e56e26fec5ff0bf63404691848509ea3cea6fbc48d2f063ca26f8d39d1ca92b862ff85fd15c1122624496f49bd713742718f169bbf0b846d84dd7854e39526e9c49b093e3ca26e7ce5f1cd216bc7314daf9b5e336a6e6cea71b935e5c78b4dc59d020b4c6c747258e4a59f26dfc5ff0bf617e4635850718f936be96c94fc947f17ec2fc8a3e9b4f034436689611b2f1b9c6aec7fb0bf608f412287f30bf250acb088d5d259a2c1a6c8c48729f9338639989c499bf16fc705860d08f933762ff85f90a16140c63649779e4225dc8614cdb8c8e3a1266bc5ff0bfa018424484648973)) (q (ReplayFast.packedGroup 6 0x1ba20dcc5072389020e713821509ee13d40dc85010a0e020c30d838681071afc00784e30c1a14f46fe8f3b0b4e17940418bc71ed10e1e71382ea83730854713800f0d7e17ec2fe85f9070e34ac6a982db09c6130c68985030f1606e21c3c21509ea13dc713800f0d7e5324be8950f100213cc17584e3219908560b0835b1c4e0e1c10a85ff2fa2543c638858516590e1e10a8e0b0b521734307860d07de062491b83868b9b003c35f85ff0bf216fc69284e305d61f942d2c6bd19ba5ef21f7c5a90dae382c1f7800f0d7e1fdc2ff8241047a1fcc307860d0bce1794000847d2fe60bac2718be1198a349c223c3f72c850bae0dc800e842b003c35f85ff0bf617f46a18d451a42179c22882151a150b6e2fe85f908a234aa0dcc53d1edd058e2d484cd0dae0d5ca0040df801e1afc27184e11ef50236004977e81071afc007803d090e36ba031c0d9160d003e0319293001d018e00784830d7e018c79180831e52193c39c82d11d02037c78b84db1772246c48b894d12122b84788867105b21aa472a87990f2a058c797808d11d25f6a06fc7391e46037c0dc94331e5d06e639c864f090617e40dc86a9039a1e6400f96cb147106e61688e810ce23c4457081b91221073639c864f09061aa43cc87950d8218ea06fc7390906036c77b80df1e5e13944528951037322c43e140df8c9e1af422394f50f3207343e885ba811b17ec2fc87bf0fce178c1018ef68107018c791800f09061afc24b848b1b1e3c4404182db1caa00ec06f8f2f03723c5c26d808d03fe080c70e835d1ded06e635e84f5238216fcbff957f037257040b2c32f300e1b9a06fc2db1caa13949ce88af129e22941af8ef68107003c2458f11092e363c34080630d7e037c4a58951120e22c40418f2f273a5e42041d44300de3c8c241865501061f9c3ee87d10dbe036cacb8bf904c6270427a85570d563c5caa78f1c8107510c24182eb0e62020a06fc00f092e363c2458f1128861a04241816501be1b7c39882ea82cb018c791800f09061afc79784e5114a3bdc0b28ec70b4a1f543f0867482cb1afc0b28f2e8b4b3b742ff85f909ea04f47639595295a3a0431682f919660d5c1b88ec281bf003c24b8d8f09163c44340806301be1afa175cbab224e1e7a06fcf23090617ec2fc80830f7e1f9c3ee8ef72b2e080c27a82eb0bc5020e32a848329ea3d2c7108f1729b60be426d88530a39018e0318f2f0fca1b9c03187331e5d018e35f80df1caa003c0318083273a229c42585a51b1e125c39c8f288b4b120c0ee8f1115c25e4a0eec4f500de337a06fca7f00c5020e0b18a7f1ca9018e00786bf0106018c06f8d8e82cb058cbc840df89061732031c48301be395424b8f2900c6058e4648f1681bf0b6424b8f2880c716a470585bf0c1e183424685bb00c63c4204dc2d91e51020e00786bf0bfe17ec2fc809b022e029428481651e2e37ac05a8f210d5e29ec5be88c9123e395443b81371b1e00c404180df291a058c1b58e1c8137003c24186bf0a3a026c00786bf03ba1f5c78b88c91caa16941b38ef68faf179430684f509ee169c7888bc709163ca22d2c5ff1e2e3c8448f88b110ee02d46f58e6b1c3a0dac6f841dd8c1a003c35f85fb0be61f4c0ee839f19d65b6c6f582630ef211262c08d32873f17ec2fe8bf10fae036458041dd8d7e003c2fd80a91bd6059627a8f11091637da04dc4830a3a183430785fb0bfa4d240b985e70136160c5c5409b8bf602a46f584f501361de4a6440a98b062dea04dc4830e523ca424584971e22363c27d847709fa518c5248e1d0a7e3c72007c00f013602a428189a92d1a3cbc35f800f073e387404d81650b4a21bc05489a9140211b46f594c90ef21afc007839f1c3a026c0b285a510de26a45008deb0d7e003c1cf8e1d013605942d2886f015214144d48a01003e11b42fd85f9089214fc2f68d5f1e3a1fa42c281dd19262e52500c1f1007217ec2fc8d310a7e3c7404685a11e2d26a6007839f1c3a24362a48f22815321bc04d80a91137337428c40a9873e003c04d85f910de17fc70e80a501522e140d58d8e90df1afc1cf800f013605942d285ff0bf61404285942b2fe63cbc32e8d4d1a461b446a745a59c3a17fc2d285010a1a21bc5f081fd1dee05a44d48b7690df00ac2ff80d9159d16962ff85f910de16945f7486f8bf221bc5f385a583fe07f42d28f2290df14142fc96fa82cb026c35f85fd0bf2059410a8bf31a8a141469580d9160508562ff85fd0a1a14045f58d2101b22bea0b2c09b001e17fc2fd85fd02ca085428085e71a8508562fd85fd0bf2354c6a285e90a0634ac6ac86e72f4235520b2c09b001e0e7c7918165046a17fc2fe850b0a0250ac13f86e71a420854117409b873e1afc2ff85fb0bfa17e404d8d111a26342c2848cff15da03645ec865d8bce078c13f822e81370e7c0078e1d0d7e17fc2fd85fd0bf2026c32e8f2303fe2f5c5ee8bdb14022f54284850709b6139478b8f2f09861954a7a87dd0f62226a32ec09b073e003c70e86bf0bfe1974307860d121a21bc70e8bd503fa05a477b8b6913530d7c6d9490d814a14245eb816916d521be2ff85fb003e243406c8bd710de2f6a486c01f0bfe17ec5778aeb10df14fc224897d1e39197604d85f9001e0e7c70e86bf17ba07f42d2d6151ded026e1cf800f1c3a1afc2ff85fb0bf2) (q (ReplayFast.packedGroup 6 0x14140318d3081bf09040dc8005001e1afc2fc80d901be0cbc2b2850308a22bc206fc6bf001e138c06f8083089e0ff20dcc6bf001e17e40028be709c6037c041844f03720ff61fe968d0a2506e600780050bf217fc5f785030371037e06f86bf000a0cbc24445658bfe17e45f78d2501b22bfa06fc005001e17e42b280a50b56141406f8be7037311445ee40df8aca02942d585f90b4e318400786bf09c206e406f8f05098639222d5c0050106003c35f85ff0bf22fbc6928b8509c205a471a45a781061afc0fe82031c69159600286bf091317e416dd6fb18c10856041800f011b152c71d4005842a020c007844f0ff617ec11e82450fe617f42fc808d046a51941f882db01be34c469581e3239a33941178b7d15ea09f4002843111ee23d444089750e7e340c281846d28aa34da16dc083011a08d42fd85f90caa1f9c37487d90d7a4efc0dc8d30811b085404687e50892023410a800f05b65a343f28655065e1cc4380872f147a60344ec408d842a003c2fc808d0912078c16d85651a06169c2d584fd13221c822d5c083001e152c71145a7811a122400785f90aca121468145a58e76098a2b2c083001e113c35f84d709c63d7c289ce410b425ed2244c00f0bf617e423bcd3108a23462046c083001e1afc2fd85f9011a34c427182eb8a963902046c2150a06120c2dc81f1001e1afc3fd87f70bfa17e42f482eb07fa34ac69b8d3b08da02347af86850c8617da046c6bf001e00f42ff85fd0c8e336c2fb88fd2806023479a42eb8bd2085428185f90b424cac17542158106003c22786bf0bfe17ec2fc8d4b042a34942df84e308ee16842f485a52f6a390223bc5bf0bfe17e42fd8d4b03c6020c892889a888f151c71a439f8a96003a10ac5f90bfe020c00786bf1a4a135c054c54b1c51020e00786bf0bfe17e404180a9073e135c27181b91ebe0d6c32a87e51d9617d411485131e020854666958507a23aba10ac0a901060e7c0dc86bf001e135c2718f5f0fca55d42fa8215088e0b6c224c5030dcd111e11480db0caa111c2db84750ac9111e3f286550452036cbf487790e9a168c52e830106ca563c553439f815209062fc8c60842b02a42fd85f90482346410a8583172909062fd85f9015217fc6a580830a060ff46984215815217e42fd85fd1aa6530c39a8d5f0bfe352ca87846d0b0234620fac9350a5502a635f85ff0bf602a4052817303ea085457e8bed01b2348a10ac1f5015205cc142808302c21fdc2ff8241047a1fcc10a850b07fa37745f08d272c860fdc1f88cc506b65ee210ac0a903ea02940b9800f0d7e17fc426845118b507d60fa85010152020c10a8173050a37741cf96db088e054c22443e38ef20f8a224c1930f02029400f836502ee2794573847703cd111e052801f2a1e4cfc23b880902ee46ea1cfc1610fee090411e87f30bfa507c5f18d2f27a2331cb21421583ea141c041800f0d7e135c27181b91ebe179437341f58a02141c0548173050a0294041800f0d7e530c1cf8735267e2004308973b03ea135c2718f5e83eb17ec2248d008373003c35f84d709c23d52054c083001e17fc2fd80a90906140428583fd1a4607d49d781b91eee5c5c1b4836b042907d62ff85fb1a462ddc3fb824106d217942f38d2703ea2f821fec00f0d7e135c27184e11ebe5a347aa40a98106003c35f80a909ae138c2708f5f07fa3d52054c6bf0bfe17ec0548cfd1a02142422385e71099111e05485ff19fa14242fd8d0101061afc0dc884c842b5bd472840a9810617fc2fe80a9042a14245bb8d21088e4ebc0dc835b06ca0da445a92c92e2e00142d38caa888f17fc2848b770fee09042f385e517c2349c1958ca100090856054800f0926111c1b485e706ca0d6c45a97b90429111e04193af1eee06e410ac01f2d4a570cb8b836922ca36220fac365194222d400241b994ce5b82054c5fb0151020e2fd80830372037c10a81f509ea1404223848909e72dec2c18d00891308542448369286d122604181b901be08540fa84f50a02111c284835b001e570ca31836506d20dac45a97b92e2e3bf472884891b11111e2fe94b929e633fc2c08d2c83eb08540dc808306b605841b283690b560dcca1b97b9088e13cc2e694f303ea56a22e6d6a52b8644a417c956b099913ce10a83690b5650dc27944478fee17fc120823d0fe617f45f58d49088e332a2d5c5ff0bf631aa2d3c39b1dad13ce1ad83692f7206e410a83730106037c2798365116a05843fb85ff048208f43f985ab0b4e2f346768cbd2c8516ae3fb85ff048208f43f98b151712231cb2145a7842a0da404181b901be0dcc2ff8d27010606e406f87f70bfe09046508be089e717fc2fe94b91a41085604181b901be17fc2fc82151a490fbe2a38eec842b13d427c84f7010606e406f8215001e113c2fc83ef298616ac2d68ab5098629f42d390cd0ef20c04b2b804709e5169e2fc8a7d042a516c300970b0c9e13ce4c78d9d1a050fbe27a80830372037c10a85fb0bf21574be8855f2a1e202412985b31abe16145ca43878aba5b8c2af42158bfa17e469541b98d7a0e1c32a81b90e9a4d74a6183690b56036c5228a4d2cf906e635e8387010608540dc850323890e1e32a87dd0e621b820dcc00f0106085427b81b905b61af432a95070fce1f4406d8a4485b717f42fc82db1a25085635e8655256e) (ReplayFast.packedGroup 6 0x2a600189c680e71d349ae8003000a21942ac89c680c7018c05480050e9a4d74082807301da092c76f4073800a1d349ae8105003e054c0258003017a00b4039854703de3d02076c0050e9a4d74082813304a602fc0764133800a1d349ae8003026218142ac966d0a8e3d02082c15300960294679905d041e086c9f48105033604c2054c005026a018c00281671aea124c10a82412cb6390405485b9048a04ca120c21502ce35d40018e23089e00142ff85f92f2a090472097290dee072470a80f3036258442248b848483018c2ff85f90482151c09984d51a4909060018e230bfa17e427a846d1c521354695421582ce35d424980031c46018c00285ff0bf2085412082971a1e13d4a4980a92f8e358a14bc1671aea124c12080031c46018c2ff85fb052e3434054860f0c1a25f214bc0031c46001427a85071c525adc7208245abee245425c42418bfa313a10ac1671aea124c10a8241052e000c71185ff0bf617e46878d1909f609143cb429782ce35d4249821504821e6c03180050bf617f414b8d11302a55849f0429782ce35d4249821504821e6c0018e2300c617fc2fd82971a1a02a4307897c852f059c6ba8493042a09040018e230bf613ec3cb8c51048b018c2d180a8848338ec6ba85fd0bf2072470a81b10f222db45b882f916e508560b38d750926007c0018e230bfe17ec2fc864f0ce2127c1d282df1c2a06c45b78b7116d62a7c27d8507060202320b3c16705c238ea0b3c0050006388c093806f0942011400f80630bfa17e424880a91a2a358c54d81731a2616fc27e899080c7018c29e8e2e824f12840378adc811b193c338955e80c7001429e85471c863d8a007c0a51bc5000e2fe800f0006059c10a80631b3e1a3c7b44063824e059c00180630c860232031c1270482091410a816719b2000c0318461095a152c6ba8e3b073e26b4c068e14848b02a40b341278e9a0014025935d2986091482e966d19e6083c14b86eb024e5e1a14bc005041e000c10a806308c2367425685f9018616d43ff94a518a50916230874d26ba516c40480a52986000c0318215095a00140ba8365141a358c44485b4842b000c0028245042a04bc71d800f1ed2059c6f1966d0a8e3dd2122c1671b22212c4b58667042a003c1228e2f2b161192122c005025e059c6c8884b12d6199cac582dd042a059c00283ef1c12385210ac54b02cf000c03180051e52122ca7e890b123237340b392d51b1d059e031800500063ca424594fd121624640078f1d1b9a059c0f78e1d122221ac030918482cf018c0018f2909163c8c0b38d8f0a9224fc70e416780c6000c794848b29fa001448589191b9a4b52001c2150006037e397864f0e4a54bc37183012ec9000e06f80030482059c6ef4241826a001210ac0df000612ac10a8db1000a04d40b3c0631e5e335c4858919000a55740b38f5f2f2e3aecae8804b05d5059e00284bb29b2012c0b38e40842b000c00280d10e5e471473b82151aba03ca10ac5ff0bf20294282850d2f962e1206fc003001e3dbc39791c501bd000e1708002826700147148d151c69000e10a8063001e00140018f1d1b1e018471c8911121621ac48c8dcd02663c8c16981efacda0294bc2413380c6001471c890b123237340028549026a5e1c70e4003842a003c00181330a8e111a099c2150006191c12086cd001e11840028cd7109623f44c484df048a0a5c0998f4f1ec6152c061947703de38bcbc28301009602942868e73173504ce1228673052e018410a864f000a1d3431e854b02663454708966d059606842e48e5e82671d3414b80051eaa38d406186c500964d74a6197870a5e16b409988fe848b335c488886b000a09142a583fd1a2a114a1feccd70a96244443582151c223a241b28ba31dc5091666b891110d6003c23b4241842a1b343408241048a135426f864707f911de746854b174638bc232c3651dcd0ff600783fd088d114e71a8e9306ca2e8c1f74447800a367c6d28d151b310ff610a803719ae0184488886b25b6003c00283fd1e9e3d8c2a58a0f1c5d0ff6002854b073e3d54bc48e34873f08540028d151c2259b41138d6285a7167c70e424580c608546c780631c72244445882d914b23952120c00501a21fec2ff823d048a1fcc2fc8d0319fa141c2848d0515d24f5438f421580c612142468d8e800717fc2fe864709aa12e4001890708ca23f4aff40df800a04d40688f6f12c21ccc6cb4083800a04d439991c51b4d018e32d92690009003e29e853f001e020c2958062810724cc484853d27362b84740808329fa35bc7944083891a122c6c782d31e51018e1ad939b1d85003e00294ff1c39001610a806301be001430781b90106003c2a58e2e842b14f400741b98b4206245f440df810602a400740638106003c03180a98a96111a031c00500c617943068083001e1afc05484d72efa241c47e93cf0a9614f410a8e2f0c9e1ce42d18bc72d0a1afc0418e4111920b646ff4063800a1afc00785ff0bf6018c05484d71a4614045f2817309e502a604180a9001d018e0f880630fd217ca031c1f10be60e7c3df87e500c6020c35f800f007a17fc71497591c81018e0028083001e1afc2ff85fb01b2348c2808d0108a6018c0fe8e291c5a3902031c5ff1e1a38b478040058bf217ec06f800f08ee17ec2fc800501be2fdc2ff8d4b0d7e)))) (q (q (ReplayFast.packedGroup 6 0x6660cc85aa81d70f4c2d58399285603ac0ccc5e9133905563e987df04c503ae20a80db04f6474ca0a875f2d5a06641ca839306b608d478f80eb02a9066606d8199282d0afe15f8ec48b570e64ac38ab88b4f2d0459d8b3c89e71ce427945a3826e272a2b2c3cd014a145c055894313861a9c9cc939b00ee12b2297c4031169128e141819307965ecc25191788a5b09244f8452b8a5614fc2a590088a573e9c29e8faa8a3f0a0c0c88dc28213147c28481088a3f02949ed42719886197c6074109864a04d409c832f2d8a0b7c336870f0d860cac07b968f231e0b842df8457021209c40528b2b0a23160c625427190165b84a1580a5132a50bcb0e8511036209c4ba68a9916de2d645b58b7527063632084c32f2d8a115c09a866d0e1e1b0c19580f7231e14ac4ca852d0a3e0422296c66d065e463c07b96c7065614b43b186d529f641aa296c66d0e1e1b0c07b96c7231e564c3b194fb049d14ae197866d0e1e1b0c19586ed0d0202942958b2b0056318c61e826f13c6334cb67839b255a0d0c60e452b8b7e04e4197866d0e1e1b0cb63832b02125cf428fc7e90be60d5c8da4513afa21d34b164063864e1ce419783c3102e252403184f393f20b8a031c32f0e661ce41e182b12b1e1ddc031801f0a3e35ca25dc4ad0cb6361a25cc82b0cf511c6197847101e50bbe35882ee88e313cc25d850b094212e428984710a5a14ac93a8b9a8a5b5f145cd452b865e557440b83c1033d144e19788170976142c28184a109721204be3965489e7128425d81c90a1612e4b2a44bb8a06126c250832f00960d9435280f1065e03cc9ca821b10ca1564193842689731ce441d84f3097213cc24f85031bb212ea279c32f102d133e267849309224072267d247092e403a260c57b191112e625c84bb8786563a25cc8090ef22fe2244cb7f1a0d02b6009801b192a02b223bc1bb0c3911961318a9f099d116e80f90a909ba428a22cc479225213d4008801d033616fc2d4860f15cd114e4899130889300d49c5444789f25aca203ca9f0b6614b455043fd850a38021f7d3ad17f90e9687d90ff09ca409a1c5c8110e5636049e24389a40614fc8724345882a08863b3822085375c4ca49422d8e56098a110c76304420d4c1ad92792e8650acb2a8da92c2d0886116822127fe0a6caae939285370884116835b28be50542178a6284431d3c14d822d149a20d43e9822124d20d4c1318359074a0e2c1a2838915e621943528069008a00b21d2c835064e116440b97cf2fda2e84171422d874a1f7c11643a5874a0d6c11a43a58e9e0a6c1d2934f080e030483f92d506660c4c17b863d28560d4c17186970a390e96a0a874f06b6517c1d280c12ba20bf400a8313069a0d4c1ca43a5a73e50543a783532b0e35b4be7422d87a64c1c1d2876328561f4c1a982632b0e0ccc1f7822d04f259521f7c74f06b20d4c3e983a505360f4caae881707de5f3c1a689b305ee01144a2855a87df0a6c3c183890716042c57983150226132c815422d86a6561c1998359074a0d6ca15822d2e86521492e81df168a51ec9a39349292e5f0c2ad43a58e9e200c1d2833f06660d4c74d43d38fca1f9c3b1942b14be59521d2c32f003e29321cfd291002a4f8219fc3070d9e293a18bc3172d41000e001972285d7000c97542d38006506a165c0031e1d04fe001813e852f000c9b4424780065072122c003111909060018246847b000c42c4215800622120fac0030ff907be0018966839b000c45141678fc21f54131414da7b6195c75f4133a4f21fa4a3241078ebe1d9c52e4105a8ca09e40e2822f04aa36a2035c06b28c503be0c8861281d3162c557409b95aa020e0528b3280e72f7c68f85df17b9018e1978f150182205c96a8f6b0d49013632788150c79001662c8adb01122ce2001c0630a96000c002804d29fe3c42026c073000a01346c7812f003e049c022806302c20b5c16e82e11caa3ca42e588a7120e3734743946c809b04140398063000a00cc0268f290ce2020c72a809b026a3384559801f1e5e3a9c84488a7020e241c0e68dc881371ce4046408380e6026c026c063035604140398161000a17fc24b81331caa01341b380e901063c5c27a80ef014a2daa099c497291e041e03980630a7e3c743a681ab006604142ff85fb0bfa17e445388af120e21a449e89c90122163c74080090a921e2409e8f231e2e0f4c26086af1e5d0416039848300c612846c7853f1e3a374c00280e901063c5c27a93210b422432074c063035617f42fc891f123622c449d80e8810704140418f2e820b018c0d585ff0bf617f42fc86af098200248c2886710c624ec45480e98b1e1e4476e82d5291e3952039c0e90009018e001800500c601cc70e8e2301d3196c054c49b08b501ce031800500e6086c0548a952d4902a6002821b0152041c002821b014a4f32039c0630152001403980a5003e03a4082820f00022952082c06300e6029400f8005009603a451889cc81d3001405e80bf0c0a0d6ca0f94ff1b9a3c740fa8ec280e7001406885fb047a041406180bf01825a9411380e900e616c49cd8dcd1e2e3a9c48f88c51b7e317c51f8ad3190631fc4db8980820b02a408281079c6600140258cf31e3a0d6c1b28ec31dba02a4002804b02921d1c295893711b20cfc1b8814d300a3a02082c0a9000a03b611280db020d) (q (ReplayFast.packedGroup 6 0x5eb41178a8d107e3ba43b1939b094e07241928b2b0afe184a117d7ad2736129c0e485c4843b5eb49cd84a70392171432897ad0ec6146432d929b002e004c008896d094e4e6c0e48fa10936120c3c48ee90ef20254546851304a6092c12d881d107e087474f94c9080e08bc330802b23961c9c28a8b810c16257c47c93c10afe2d6a393d0631c2e28747f8472586460b122d8c5b105c51c8e01180c11ae11c3e8bf9233201e0ad46bb8da288fb13d42df85a91c16183c306800108f91c1636888d68def152c01e46eb88624eac67d46e9a0b20b8a161c6210c560b0cade46e5967231642c68c8e88cb13dc2324395872a36d47db8031206d01ae0da806a8dc71b945aa86e3287a499a372cb550dc6129c93346e3a9ba40dc01c90a08dbf5f1c68e46cf84c62acc9a145378eaa14da362d63b0b251b0e39985170306146235fc32518091aa6631832f15991a3e415882718890cee41289a72d690c56a1784970675083ebcc8c9e82a3036c9b880c1041e086c0a8802d142a0c5414c468590221d4427f4675813228d2339c8b510864652336c7912c4510a63f284291c41197e11a937d0055196605287048caf0364015464d8e364a84b8e4643a38627d45e74627abae5992309c32f022e308404d9329188500360fe8e6b001a221a302c471095917fe39981c1278517de32491f08a87600c50485428bc7140472345cda2161d1431a4115822a44522e5c0431f390106020803f2bcd16ee4a393fb09965c647ed81308b6b4a9cbb945ad8c561c9a2d5d46526bd169e2dd95548aaf58646094539807e52f404844b580ce12344f3859e845f4d441174303819a0c0cabe44a98dca146435e88ba88d71b9c3b181c10dce04d432a86e50d7a1c94a9780a52d1a060c2358b9b014a0cac31a8ab90fba1d4a235c1832c510ec631a83970b4e08eca8b8b4c838325b40e08387abbe60320e0d52f0dce5bfc1d881c1094a060c6dd8387043a1e841269358870f12943b183b12f1e19540c180a5064a501c7748b9a833316ec33a84ac8307142c1c381830a1a11ac45a8333059e5a340cc438783060b741c387eb2fe50e1e28696490306142c19982cf0333142c32a97f32b9220dcbb44183afe61f9cbf988370a1a195439986e511d212d4a9791030e4a060c23588b52d1a18441c3824d03310e1e9b788370c220924b1388b50a020b8cbe687a9070e4e6ca6184ad1bb22ae48ff4387906e18441249627070e12b4bd2855708950e1e41b849b0ec61e1c60c838688d71434c064381815622220c1c72f0c9a0e0428695832446060c7bb8611049a106619982d114450e0639788370dcd0ce654e855c833715842ae819b28d10c7e07e8123265a52ca179c6490e4500f601e90d905e6438c19c90e50a723e8c4b6909d0c8a0c7a19cc03d21b217fc17990e30c8200f486c94871f460c7e2d597ac85e700f432890d8807b00f48728733007a4394b46831e83071cb4b46403d830656ac7d182f321c612542da890511620c7c01e902307020ce406180c121ba42ec09a95e321ae22f41ac90c68703438c152909c867300f4827902285e716b416c909d03065f5c7d141838bc600f4811831f0d9a060c26a90dd0b9632c201ec4e30672438c01e8fa303070b5c84e814589225bd201ec33921c6138c01e8647087e384c24a929f139e23f4482909d251e21ac2fb82c702360464855828f0cd226c402f94912a7611ac04881830ede0c1c17982e502964cec86e88cb119e02d446e8241109205141c042f38672438c2718495139e427416390ab0cd211ac94f88fd251e52443b7803d13621c4c38a8647120225ec482887725560c7c2dc90bb0d6202cc1798a8f052e12720eec4a103b90ce61708fa30926273c2e6431f86720c7c1f892b48673184c30d431fa1c218143099023213a438431390e5041a43742e090db063e1c4439c90e3290e289c7d1431f8c4e439484e86132046438420c820d21ba170486d939d114e212c18f90e3290e3e8cb099505022e2e9218fc62721ca4274309902321c2106410690dd0b82436c220939d114e4a3c4258649051a0b44ba584a9215600547d182b50cd657ac19c9721063d0ce61b792ab0d62537c45083cf06721cf41a690c68c4f4f0c20cd09d0c4e3e8c20c90d9094a438c32285aa8833120c84e86132046106487045ab8906129424d85aa8c4f120c3099023213a14e425390e5139e436230dc2011e91184e87094ff0c0b151c86c45ff92da42722fed5312a0917ee06185f9809e4b8a2fbc2c72bf242aa2e6c2d9213914e616b82e121c60ec486c85cd026e1ccc4e285392045178e17090e28b9b42742418655025a440c81196f721b9172e25390d909060b5c872909d0b5a5bd22dac6470b5a11522d8c3232fd916b62d690d909c6135426f902321ba438468a87ee8b5b25b4bd6865b252242742419269009219248118fa309ba43742e086510b57436c83990e289031e54360804c872b00f401b80431f0907a636a81e91d9e18f417d9400872731c459683a1187d0a56139826d164d088696484810cf23cda0ccc65930020a52073c763082a039a075c4a72f1d039ea15839903320e64ac385ab072603ac0738333106a29cc13187ad0e660e4c00f82210ece0e44160862681cf0e4ca0983270ec2039a1c9c3d32829039e07397e30496096c93d880d28bd) (ReplayFast.packedGroup 6 0x1bcc35c47358de64c4c9de40418082428238fced50efd10bea0a842e8d771bd435cc8270e3d1a7634e82d90ca2280c2b485830af6317459595a918c11a7606f8ff50ca23fa4a2c84df09aa3e2c7f88fed1c621bda2fbc64b0bed1996aa189b48c231d9419f419b907a1de40cd8cf104c5177e61d8c4d168e31645658c5101fe2502214c4290dcd16960378bf88b2709cc41792cc8a5b05d44f9451f82ea520a255c1752f8d013602687991fb912a6a6d88891455093628e8f590b49037e39c80df05e61a9c1268e2108530f4c07943b1964e2abc52b8b2c849b037c39c824d0fce1a9c710424d81be1ce416f869705e6007c21487e30d4e127c255818305e6007c71086a307a61af435c87cb03060bcc00f84830c9e1a0471086a30d7a1ae435d84a90a325eec5cd824d28ba4d641d8450f96562ccca8b8b2089df123485c861e89471e3433293fc88cf03cc40b817315b9111e0b98b2a848b048c94282448813307cbfe8c70831b1ed43dc869c819f0a0c28f8f77108a1e0c19683231afa02940d38517039214b4287801f175a17ac0b981c7031a235406784c509ee22ccab485f2878b111c59542eb83a61e9417543bd8262164c65443ad9e623c9a179d5df05e50e760528ab886e3119c84b433b88123bd4b4182c10f7632d20e2c121038a534a090c1c518ee04840158173073904861d681f118c6515c0528ad702420ef419d80a515ae318c0f8945702420ef43cb83710a0231bc07f921b03a635f461a43bd991a07c462292172f024f02090c1f1014a2b5c3cb8c6304ce071463b83bd18fe0dc42808c6f01fe12c4090888313410dc60e2837118ed0ef61428ddc875b071463b839d8ace32121b8c56918a90cee1f8941885d3178473a41c586e232141748b35038a3ddc2dc80a515ae05cc0158267050a4abc1de8d7d283232346d98c3507e227840b087a5004e322c44c8362838b0ba459a8285038a322ca798735107a2a041e28e652b52510c5a741c585d22cd4622868f038a05cc0158c8d278223c44b487ad014a2b5c13385df242e0cec63f858118aa02ac0c9977525a656a20e2c2e9166a05cc0158285014a2b5c0c98ddd26de31fc63187970b72075466a8c35073a3d0c47b88971102455c08f816100fa07121b8c3710ec60eb21b8cc8d0ba213bc1d6837105d22cd42518c45242e4bea277c57b18a90dc61748b3506e20e644cf8c4507960eb62be8c8a86e30ba43088b3485d31f0c17487d10ef20dc41e4978c86e31f44353879a85d331143e882e9285632341b883f5186a576c412826f0ef220f41d68c63302a308c63f962d0736118421988f7125e13bc3cdc58318a913be280850d18de2b5c25884ee86e30ba4a158c8d104a09bc21888f112d20dc42c28c8b107a6054b5a8c7e86e30ba4a158c8d0bb6318a174c02b0fae32341748c45242e4f0447b889706e2308c1cd89fd190a160c62a850d15ae177c015879704150dc62c28c8b0fae323401582e9188a4f044788969075a1eb2174c7c30fae323401587d9116a0fc42018c3503a60dc4611879b11ce225c174437180561f0c3ec88b5080630d40e987d7191a1e941f8826506560da40b482e928a22b5cb21803d111e0dc43f88323263a262c60847d9877e1f423cdc79b25911f5e3b187d18b0a322a3e1c57f19091eb60158c8d0bbe31144129217186a1e943e4479b866a0d0ca538c34873b0e64b1b8c23073a1d8c64547978cae318a0afc05702bd10de21b83328f1735ac63247879b3a11f418a46c5882222d229bc6c50a6d1e0e1b388b48e4713645d9470584ce0364382423184fa078c54480bb04610ff61af8372861f222497e83fc837b262ca24830e836f02940de81b7139918ce0ba89c28c2305d413c8d9a84a305d4128421b82e6310a082c175020903c645f863281770b341dd81750786595409a82270436012c30891d710060ccc22480f0800f19a400380ba8c673e5c5e8901a8c6357d4303c67730220b122cbc63320a61b02235c591230d111e6318acd189630242cb8c6485e70cbc23541c389ba0bca094c129088d063e0c781c28ab31ddc68b428f851e181a1edc7ff07b50c76189831c82af055c2ac444980261c8a161c63105850d161e98344825f010c2244127825e049a359c2650d651d5ea4081e10eae0f9a25fc4dd097d1e06ae18b1e8edf11047644087810e098a3b0c9ef17811d562158d608ea7007c8b243db90160f6a3a8c64f12890d2e06d834a8e8f20f44ff474586860e3a108c2112b8515662ac90f92e9d1cfe32b8ad88e63425c23392048e5f1b442ed872da7de5c32393c8232dcd184e309802a8dd3042428b46138bbe34d22e2c48b150d16c60d5803c843b058c28a821d219914561118407a736069a10ec21d0a16088ea439662843b058c285848882c753fc32897ad0cb64a6c0098011043a0be41cf896d0a1a007cbc68a8b14b620f42809343094e17fc2d881632e7a092458791510ab61ba20b1c6512f5a4e6c4b68fa1043a140441e82f914b61d8c32d929b00260054307816306da129c0e4978d172e143428584070f42088a203c6512f5a4e6c4b68fa1043a140441e82f914b61d8c32d929b00260054307816306da5e34286801f0eee17cc20386d70b520cf2203cfa11ee2105a0b1c8b302c65214117cf710be50876bd6822f080e277410e44078ca2))) (q (ReplayFast.packedGroup 6 0x67a064d42b286e55ac50f84c92071026e0b382d90456129406f807b01b6042402b8739011a193c168804d05be026c36e94ed033650ac280827f04262cac0bc8a852ad61c7c525801b102e133481c409b8456042402b8739009a1a0411b8117064a14342828b27165a026c01581c50192284211bc07b045609c40b382d9094a037c026819b2d4a08da138c2d90456129403d8109009a015c32793312a025cca11bc373106e1404265971f20722caa0b3c1670456129416f82d90dee44c20b3c07b05be0b6411b836d05be01ec02b864f05b2330c11584a501be036c39c808d05a2112c9d68b79071a4ebc1b986c902cd08de02682df00f6015c32782d9198608ac252810905a255a455c95b50a6a1262115c22b00ae1ce406f864f2aaa19bc84d807b011a01343948b9106e658b2115c057009a524a107c3d5041e08acba889e28457083c4f195ad0ff21e4c6a8420f99d22d8467a8ca316c61ae44c9949880f701ec0cdc057031b0134b2a407b86d2042402680570e72023432782d105be0634ada822b03361294286801f01e601ec595820f15721732115c64f00ae1ce40c6808d28561ca4109d42b0a1a007c3cb420f8fd21e5a03dc109009a0b8402b82df195e083c03d419b80ae1ce40cd418d80ae1ce40c684a5033728bc394418d81be015c327835702121ce416882df031a007ca76819b145e1fa43f087d50ebe1a7cbd38a470b2e0cfc365419b8c9e015c1688109009a0b7ca80871f15721fba0c6c73900ae193c2869555145e18b2084c323033606344228108831b063419587390336007c02b808d0c9e1e5a0cfd55d102e067c76f419b85be013402b8411116a59520c6c057009a2e6a0b8c8b51735059e02b804d0c9e1a7c3a68baf1735057e2b685851609042639c80570c9e1da4532850114a503262ab86f5284214ccb64850e80af1ce40e280570d2a1a9c06f87950f32013416f80c9003e042431d86c102be5c940b88d5702ce26542884171aeae05c40bc94ed021e10620b3c2df0f2a0b441ad83910c9e1a541b4834b0d4e5c9400f863b0ec6059c45a85f1031a0c044dd851a82cf00ac00f869505c21a9c3ca804d05be53b420c86d50f6e1c1c12d96bb0602158c184818d0bbd057e35380c90a3a015c17080df0d4e057c83482df05b229dc3cc87950d2a032400f863b0d821aac08481672ebe22d4b2097ad07e21b8c5858d83005620841328169075e066c0c683011376145a0cdc58318a1059e35385b282bf0b7c03d41098192007c36386950c75032634a823700ae1a9c0af80c90212160c51240c987e2032402b832506561a04015826504e21424115415f8192013435382e10d2a015c0af83250656037c3ca87990d02036c31d86c1033600ac0b382652e4a570cb53835b255a1b54835827125320c24625419b81b6042602682df0f32053435397ad0f321e5434a863b0d82084c16f82e106560b4416c80df009a193c09a85090256042434c819b05ce189a109c27b00ae0b8435380df0f32013416f869d029a06acb6581350a1200f43288213056636146608c4a846f1a9c3ca879905be042436740c9809a0b7c3cc80c882cf036c19586a705be0eb408486d523b20c020afc7950c9e04240b380db07c10326304814c80af0134353805701920cac3408325038a2c9c3b1940b04ee4e349aa86f51641032602b86090d4e147202bc04d062e2ccc34a82e10f2a0b7c327805702be04d4b209631003e0cccb9e875b019208da0afc05702be08aa11bc249067908ae35387950f32565c28b86e90fd20cac11b415f8d2a037c3cc804d0a12007c595865102be265427b848082bf1fa416f85f3031a26ec18040578d4e037c3cc8763302a111ca54827f06ae0da410c822b02be142400f805682bf53ec28b86e902562a64524885080af0b6435394fb05c2015c16f879505a20e4434a804d02be2acc22c84fd157e5be4098415fa9f61e543cc864f0a265cb40af81311f0211944dd84fe862f0c5c06d82df116a1a54353804d0c761b1c2d685b386661edc28b45ad8d4e142409581090336575c5944317809a2cca03dc5b10d39013616c82df1a5201ec0268739062e1d8cb3f431780f6013418b85ad0f5e0c0218bc04d0e7201ec052801f0ea24dbc28e404d85c20b7c97e888900f6029439c82d114ca16cc18b804c8b670b7c2d9431790161a541ad801f06d20faca768317144618ea026c2df05c21ce4532869525fa029400f804d1566106416f81c90b670da4339407b894a01ea090c03525ce272203dc7b500f61a9c17082df262e0da4a0c8c7880f704843af87b502ee05bc16f82e125fa029400f869f05a253b40858a3100f600b2090c7b506d20b7c32787b50d4e0d6c1c08175024216e43b495010e9616cc262c5c30c2504863da86a70f720b7c168938105c2037c24181a10f760b7c3da86a705c205d4052801f0c9e05dc3b495010e9217d41428a790be60b7c1c086970e72029400f864f0d0216dc2628121005635a440c85e3158a10246d086ed01fe195c7928cd318911eee7ff9177245603848a347b985be0e040ba864f0ed23b3c36a47b585be069a3adc75b067e0f823d6c84126d50dd65fd8d3919a232941ba47938f26265cab7479b84e609dc56a4797aa022e32291c0db009e148a3bfd089115e21a4070953722f5150e2a1803c8d73) (q (ReplayFast.packedGroup 6 0x7145938b33064a09dc59086f5055e4d8c1f8934d270503c661380c98da25af200bc087014a4f6c1958135064a0cbc0e28017010e0294179850501922cac5938b332eba037a064c57f1886303c6368c610a762a44b0e40958f563092041c1a92ca9005e00b8087014a01263b19654802f04d49cd97ad09360bcc3288087026e029400b85f500920d9c1af809502ce020c589916124aa498c5ab901a812b04dc043832f022e15fc995906901e10126043801706564e6cbd6849b05e6194409b80a5009202549bc857f266102565c983ad02cd012632d97ad0936036c04383c30f2e288200bc65b002e540404397ad093602945cd956b2f622eba00bc139025604d49cd97ad093614142418651010e04dc052832f0f124a444b680110026005400b802f01924f8486580951dd2078ca3292790b720f6c1f8835f2f1e0c940b180490cee207433081c510c21b443e689a312ea1c6c38e93fd0de629dc59640c9a5225eb432d801709362e3404380a51d7d021e09b850d064a577c021822b010e57c431f82e328ba5484162862108ad021e08895df008608ac17c81b3010e04d4286832b0a1204dc6ce976d295a0b8c14e8787073a0322115c1b30086021caef81350a1a142409b822b02223674bb6847905c60a7418a42718aae21b41c941b38086021caef850d0a1204dc138883d2f5a0be40d94271810e02945bf425f905e1a3c62341b39b3a4d0c40240878a1a312c0438111a86a1f94c034087810e538a078d2091fea47dc832913d0c8a00c40d985792115021e04395df0a1a0cac07880f78086296a078c0a52cc9021e41e80872bbe0c9409a82870a1204dc19781170456442cb0e8bbf033e382c2d485f70ab203dc77989df14260442043c25f010e1434aef832b014a0b6452d9664810f097c078860d0a1a18fcaef8135050e1424052961d010e16841b587ee84bf143431f832b064a577c09a8509014a09c464e961d095e301c61d8c5704be2ca2138c50d2bbe1424a56945d295503c62868135026e577c143973d0c7e03c406480a505b248140d8879116e5097e137956f11ee24bca598c4c810f382c2d484cb246e0624098801b0046021a12dc2172c0d08ae28697ac844b089405d88b4841f05d40734149829228620ddd4bb178506a604a8ebe831b1ce430241798bc21cb20b3c0a515322caa0b2cb190d061e2a088d04122e2138c8b641098272183c28e40dfa216109431a40c982121424885863501be032419582f3187627446294109a2160bcc0b285be81bf0bcc19786bd09ea392cacb85bf106e1b82064c32f0c6a442c97f85a2813704d4214408d814a007c089861d2b8d01ee0dd8047037e029400f8c9509f228d202bc73b108d0126bf6802d00920b8a026c6c91445010e16f864f0d02013402b873905a20234170810900f6036c115848301be129404d80c902ce153cada8797022208ec55880e7072e05e4021854b0a8e5bd41fd9799115e21a40c6852910b642c4b539046831b1934b8e874309aa21e45a689290a024e940d4417982f2403c8028fc31b721a6a0bcc03502f10446327805700f6036c0b38739011a1e5c064809b0456129406f8109009a0b8416882df0d021a742fb825f006a1d7cada854f09061bdc2a3835b022214f49b2916f04b647ca088c0db06e65ee41ea95fd17321d544cf89e311ee083c3fc86ed112e044455a879326a20dd45844179836206340bc425f82ce153c04d822b094a037c24182e100ae1ce404682d105be1a742fb916d23ce00d412dcdb924dd059e115804d00ae2e6c280810916be1ce4340816704de096c0d88b650b0a15b44f186f31a8d096e0b3822b009a015c5cd850102122d7c06482e10e720b7c340869d07422d942b68d4726362c120b3c22b009a015c5cd850102122d7c06487390d02059c0cd823726362e3c2b58b9e846f2adc55d419b970615ac5c341678192026c11584a501be120c08482e100ae1ce404682d102ce063601a80e110ae192ca7683070e1d059e01a816700c217240bcc77f22fd059e8bd854b0a7a42c4a0f91808193015c115850d0319026e11584a501be042402b82d1009a0b7c16c82372b6a097c04d850d073a40cc53890cc8137032412f82370136059c16c822b094a037c03d80db05c2015c39c808d05be193c3cb875f04b6389c0cd817884b7032411b822b00f6036c08480570e720234327930f175e157c9ba825b083105e606482df00ae0b4411b95b502ce04240268e27169205e2064c25f0c9e015c0b382d90456129406f807b009a40e406494c32a020dcc86640c984be08ac25280df02ce0b6481c80570e7208dc064807b021202341ad855f04a6157440483eb2e2e5cca12fc2370192059c06f807b01b6015c39c808d009a193c09a804b0db628346798338846f032404d816705b208ac25280df009a0b8402b82df2d4e287c55181b1033f29c4819419b954606c488540c982ce0b6411584a501be01ec02680570e72023432782d105be03245cd819f05b208ac25280df0906015c39c808d05a20b7c2a7819b2262445c89e913304be40ca0cdc64f00ae1ce403d80db011a01340cd419f8c9e0b7c02680570e720b44046807b0456037c252816705b2032406d8227173605e40cdc0e70f2d05e616c822b094a0b7c898854722710326286850104260d6c06482272f4e) (ReplayFast.packedGroup 6 0x521c103c2072421036ea439211008e05d417d836b044e049c9148f5b01b6093a17dc2d7290e4844103806485e70b7407442ed85ba478a16cc1ab0609093eb7a9148845f1ccc1798428840f081c2a39228840f4524325906f054e229c48387330fca195410394b52339081e39987e50caa53d490f84d7298e14f42c894c32449036ea43921109c2134c8379135243d01968378161229248b41038065233a03349cd9211139e5b447ad80db03ba01bc092854080cb0584032820da7364842103d39d115625ec4578875114e241c324803b243e085c10680b50d5e55dca818f2123f61b64bb9826703aa1bcc103949b252d0546025815083730b548f1407b803e01ac03d416d865e0c9c6b4802b037205b462581f98b0e31920b6c32f02da2b646238c13106203f44f5416d8bae0cbc414860b12b24a14b8e816c83732b54b758c43181e5dac643416d8b0e2b2a086c739021a025c9e440e9812e05b40fc80e9022e02ac9e44117812e321c621882b065e01f406294210a060b62074c16d065e045c56c80e902ea05b404b84d12791045e0b680972792140c1eb816d059e025c2ca816d03f201f455c81b9022e075e13a942d1369045e08b8b26837331c42c58b2c82db025c41d816d0d422a341eb8ebe82db025c062817504f23994982857b0ad231d20a1c28305fd0436893958e818b025ca4987390189032e39c801880f7011c23b4019a90e01ec062809710760cbc7ac85bf2b1e1dec8938019175a13fc065879d04f22d140dc816d065e1d8c04b801f0bda2ad4045401993b205d4a0f801880f7031404b832f1eb216fc00f958f224e050c04c807b09fe043498c4143ab1e449c04b832f10763d642df80c5175a13fc9a18559003e112c0a184c30c75050eac7874913b214c2065c5ef0b4200669a1883b0ab20cbc00f85ef1bd200642fa40c59d2a025ea4380c5045e1ce41938097065e142c23382ed0a0e0cb403e80ca818b1ce4193809702860cbc285846705da141c196884105621e7c4ec912703ae0c5439c82d70a1621043cf832f0a0e0c9c04b8143056227640eb877526861564395832d003e0312117c73905ae0c9c04b8143065e142c233872b05da141c1968841003e08ac158879f13b24d0c2ac877503ae093c062c09f050a1eb406280990612187401181b5045e0d343b196b8845f008c17d8019045d093e197822b0e665704b0782fd0ec63dc41278c4a83af05cc13f95c116ba583cb4f96b31025050e176850b065a210439981d7028608aa0ebc07d065a141c28582ed065e119c39988410196050e4ed879e81971ccc19780cb04b61e442458c1318e2311c4de8ad88197368463294ad28ba15d462e4097865e142c23387330e720b5c7b282cf064e141c19688410e2212bc36b809701961e2418b80ad2b821b8c14281730f5a06e46b483251256433c15388a71152213c19581d7246245f491f91a321fa11040a1432b8e661c44248848524ae46a42719604864b2b2c62682e7180d0c5e158832f1082142c04b850708ce0bb4196801f2d66132c1849815062b59947b9892b0cae5afa065c32f1082142c04b8507095e119c19382d70e720bb4196801f045624ac06596b3099660546b483090aae0e4c173969c8613027c14286748197031c06595c1050a05cc700802b1ef23682176c50b0a0e0cb4420832f00fa1ce416b832708ce0c248fa806f0e8e0bb404bc47d012e50ea184c733061258746254309865e12bc61d8acb189a301c13982e6860320ac3e78a7501fa325a176c7330e22587462d8c3d0d5229bc63242e7863e554443642d998862b5453a8c6c836f02ec0db96a685830c4c22f42b381b2509a157c7a506c509361a1840b06d908ae115824d1a3908ae157822b064e301a157c32f159508ae39985072bda0cbc61d8c4d18ae20ac61d81730456312c4269427270a21e41f8951112520dccb1c424d849a0abc2839492855f508c1cc8690849b508c1cc95b505821e1412685072cdd0a1e97d8c52849b0abc143839928460cbc0ce87852b6a1ccc935945d257a1a4427d84f52e4a1cec1268b4f132a34243b389ec855f0e64a11819d2f390a1e1cc8ea328450676ada819d02ea1f1a13dc1750b5508ae13382731791075e34381c18cce19a48bd41b381fa03fc64b41a987f60a7c70d803b20f506061938e9682ff075c9ca41798e6607020a1c1432e81059e00b87331fa104e61e68514826f05fc0c08854826b074c120412bab6a14d4a30935680431fd401041178b16311a088cb2b02d200aa052d6810e35005ea868763002d021e1fc8178802f0cac0438017022e4de408880a5178a310c1928134822f005c0888117025602940438bc5026e04e463385d726c61bd41928c148273005c0528087178a044408b812b026e2f4c9b186f5064a2ef209bc02b0bb20fe4396412b814a021c5e285d526c61bd435f4117865e0712088c32f038a005c0158111022e1b442ec96f31879045e0b38017005604440528c4918ce162c2eb948b1486267c1e183f10daa0bb46134111810e0cbc9954017abbe0444052801701ce059c08880a5002e039c043832f0afe4caa088c117064a021c195811118860cac052801701ce021c13781350256508419d96ae826b021c19781c5055e303a095d3611911045e2bf8111826a0cac052801701ce09ec04380a5065e))))) (q (q (q (ReplayFast.packedGroup 6 0x359a22fc01f08dd116600b884c8897005cb7d4447802e5282217c0172d3910a600b8816884b005c562441d802e3dca0afc01702bd106600f92868817007c31d43e1803e26ea1eec01f0d250f6e00b89f4824b007c09241e7803e079a1ebc01f15150ebe00f8a78875b007cb2b43a1802e4d221cfc01f14810e7600f8a328667005c199428b802e0a2a016c01f00590e5e00b8ada871b005c56a4389802e2aba1bcc01715910dd600b8ad886c7005c563434b803e18f219cc01715850cbe00b8ace8657005c5654329802e2b7a192c01715ed0c5e00b8ad2862b005c5684301802e2b02143c0170a2d095e00b8518846f005c566419b802e2be200fc017003d04d620e813480eb2e6c5c8801700ea14040af8a1f03362d7c0e28703165a15b4634419b83362e6c50f801702be22d4422964106d25d5c32b86f720b5066e5c88b9b143e005c0af818300861404253865b24d2126c94d939b12da0e7c009803d071208dc0cd88450a7e5d5c32b905e846f00f465781ab09ca137406c8ff11fda248c5fa419b96be066c29f8703226e47cc9008a271fdd057e0af823684674e6c0e4422f802e011c3c04227abae5982107c47b1b66146a103c2071fee02a42ff9002815302a410782071fee4e6c32f420f841e081c7fb97ad040e3fdc948801309363fe41138501090602a47c68fb500761b3402180db0c824e74b1188a7115e22ac3c48791120e21d44bd8fe7045e3fec05a86af09ba5dcca8192e10db108be26684cb07fa55aa113cfb5040e3fdc113871101523e3402180db002e147428c8483093613b47fc8667273a12fc4538ffb109616bc23185511ff9089e1078fb5040e3fdc02180db27365eb4182848309362e747fc420f862e081e103820f06d63ed2107c0a90086113c7c6820f045e3ffa107c0a90086036c14388af12063e3422796d1279e14f44e78ffb1ffa0f7480140a981521c4410782ff27ca010cb68420f8086036c12b8fb50c8a120c054871108e23fe4333868912e603ce4588e1a8153005c07980a9044e08ca054c01701e63ffc054820f1fce02ec2a483048153005c0798a5f1ffe083480183010086036c3c587911fce02ec182945f015215347fb40a9841a400c180801708d2196c05495011ff6157c26c8a1e84af0c54192896d04ad0c9688f8ffb09aa0c5e4b68ff684af3fdc1b596df05aa3f9c02180db058e095c7e0430186020b547da8317060a005c18080bb141a3fec1c390030086036c1928ff702725a9a192c4d502890c5e02183250086036c18087891f6a00fcb748316864b120c9f296d0862f0b347e043158652400a180c23300864e6c7fb853d0a8e3ff47ff941f044e1d8c17c85f485ff00640e242878c8a523c1538f8c84a3120cb9296d084670c14a7f854b1fed08ae3c886d283670554552899480eb2e6c2858b9080e75e7403982f30e7253fc302407385e601cc031942b044e1b7ca15949280e71ccc3788835273e2054197801f0e72018c079942b00e60b7416680750cb602a433f4075865e03cc39c8a5f0c0a524a039c32f0e661bc439c80f313f60cb421793ff064e018c3d8930101a203a4171820f055a01cc5568acd1812167461e407381e650ac00f939b0cb64f94a2f8a4126f631e2038c217203900760c880e92c2d006603887bf00320074215822b065e2b2c62b82732ade23dc0398075265e00ac1748c4a80eb05cc9e440738032315c00e842b04560cbc56582732ade23bc98e88251652162c6298507064e31346258c0700ea0c04b4c932501a2195c03e8c51055a09fc0f185e7046613ca038c019003a10ac115832f00e2141c1938073109a01d65658c57036612e2039d42b18b101c600c93c8803b0cb461d4019865a30ec1e1832d003a1ce43b1807100c6006403a83f11c1a01cc15896652e1d01ceb27807280eb0cb400e87390ec601c403182870b72094474a40739a06176c68f407180e60bfa00ec83b0e720f0c3cf809709e65eb439c82f90a0e0cb4193883b101220443bb877b00c65fb400d801d00ea01c457183150c1e181c5a996650fdd0c56399973d0492441462542ffaa220a1a17dc04305f10bb641f8378841f0e64073820f26cd093e00b851c8373010c17141b7836e17fc8a541b7af5a521c7da84a501b61904a7f90350062126c8a089ad225e06e40db914483730b34a438fb5223212d49cd8304836f521c7da84a501b653fc81a849b2282093c45c88c305f606e438880310c8206dc00b85af2286137405a86af0bfa13b428c860d0c1e0bb429b94d70b2216d217dc3072b4654ec88e831322310bb606d856d2a29093e0db9487094a126c8a094ff206a036c7da890f123a535c759854f228a16bc8a1870d09ba11aa0dcc4a501b6126c8a08641090625c4a9941b78cb64e84a7f823524da00aa06dc2ed036e036c8f18387245a06e417d921109c6093a0dcc0db03710bee03280db23c60e1c91682d522921924182948720025eb4241849b118248620dbc1b720dd0bb606d82ec836f06dca7f9210836f081c06d81b723c5036e06d921100ca081e2a5830481b75eb406d81792459036ea43900109364864030848300ca0c14b6b896d229101961b580db00ca3c24103422f89c25b44b7a40db81b608361178ce081b7036c9168e43041a113c91484df049f5b4412740db81b60b5c4b0806512c2) (q (ReplayFast.packedGroup 6 0x196cbd687e9093657847f586d30f121df403a41e7828a3fa4029803d002a4e74455803b01a23f2c324820713aa186c26e820d1fd900be0a28fe9005e081c0f58f8b03ce0054029803d03fa070c7f681ff1fe20836a6c853f1fdd07fe2dc865e83d70514ad88fe8805f00bc0f3c14525223fa2075c4dd230d00be009829d028a3fa4017871103ce03ac18982fd08060cca0f3c1452f5a3fa2017c649005e49bc455897b028a3fa40278f8b00a600f48fd8fed0b823fac9498b9c807307fc01c94e4828b079c7fa820d03d63ecc29d8ff303ce3fd432a8f8b061e30c47f684d702890c3e7c581e71fea026ca1587e50fce3fc437e820683d70dac37b41e783d60dac22781e7089e0c3a0f3cfb303ce06e20f5c44f03d50c3e7f485471fe23fa472186f683d71bdc7f441e79f163fa44e7939d114e241c1688483139604f4bb695791fd9073e0f89402839723fc26441bf9e42401a0dac9f7249504c675e8b432f9204c20abc82f258d053e1e0808c815b146c12d408d82ee5c9400795a9050a4bf40e58889061e0ebc04694f326de4dac21e8f77100602b48ff887302ae2ad2056d4230e5236743168a2a811b0a140078177075e05cc24297252b52023441e83f90ec617cc056828707961a92056c3e11569023600795a92ce9003e14281bf008e025c00786010502118c143400f837e02640078097050e06d40238285059e0234199400f837e003c9b5825502e6007c0f592af0be5003e0a78255037e200c225800f09fe02b4045400f808e01bc0f38285036a06fc225825d09ea183442288371002207412a81cf001e05840b99725098a0ef44ca802b187a5c5c3598d7f08610ef635b84b709520ef42b0444b812e0a1a1fcc4a90ce219e43cf43bf8bce383a1d2c6950eee1e7a1aec583165508fe10e86a483a315fc59541bd81fa074c0e881bc84170e942a3902d22250816280850b0ac9075616e84ac826701cc074961702ea04ca08ec379078e0e241df858506e9023e1cc8205011e068408e81d4811f081421581f10712023c1fc83970ec60dd42c28388840b0f041cc82050416142c0e2420b83e2195c2ee8703105e29ac33d88f70a0208fc44b9431165908161cc89d103e210ac599808f00924de20eac2690bba0e24105850b038a48ec47b889711da24941ae850126d60cbc19b83970bca0c5c0ea84b1040a13a42a2859886bb20dc41e839727d60dd2105d40f071904760f8865707820e22047c02b02d217741cc808f088e082c2bf8893112a310c445928506f20acc08e8c3f0112140461d408f80561774047839906ba5d8c105435d86ba07142bf80810896142c22c435d805605a42ee808f073214141ae96d911ee02042bf88970416116422585010ab1141604785050ec616146234505805617741cc96d90b0a23dc44b820b0ec614122acc02b02d21774047839906ba5b6447b88970416195c1978337072d0d764b08387088e5794838835d20611546593870307111216008801b2b860a141d74309890a0c222a6c54d1eb601bcb68454d89062fe47ad45418ee2182a268cbad09a10f2e1938948876f3e7c9a2410d81560432159c26705650abe1fb82ae84bf1c4412f433b876e0cea176c3cb05d90ff61c383fc8a770b7c34e4129818e04a229bc73327fd14d61e9841310724c1a299c0352a1114c635e85ba8a530fc437c41e987e207a2211c48d084513460c784d085370a6c5cd422d8e7608b228ec09b2d1a53ca28dc497285d031616e80c489fb24b4944430187b6470c18084fc8a33146404d41838306026a28cc3872c910846108849088f7570c248446586660b3c51141798a0a319204dc733049e1ccc37387630e661b9c3f3809b238a1954ac18043070e05e423296550156285c0bb816f05c65fbc23d802c88cb069cb2a41798e661954ac181790dce59f404d91c500860e1c16b82a9058e0d64256846504ae11b43b04517935608fca374515836e44fa1d6c7790759144eb0d84a704b5134e09c84ac842b108407e821488771ccc38891f1232644c4b02905a881b0a0c1e380ab26290006bd2800109590c06139830084634e7c269412f825e50ac4b0412f87821d8c1188b9a8083172c0978040846308c41d0c3a1068a25821d0c40d12c108c616f807312c250ac16e823129fe095c1d0846d095908c6289838706be4e7c4b080bb1e3e50ac039823109fe11b4127423192c201cc1af934b08de10ec1188cf88a2701cc4b0942b04ad083e10b930b2039005e00b820e82a3005c0a8407b802e01ea184c0170e15007e00f83088a23005c3cd43b1802e0ec2287c0172ecd022e00f808a88cf005c23343bd803e0ef2286c01f0d4510de00b8436878b005c1e24509802e1b0a282c0170e7d13f600b8642815b005c05641e9803e07a21a2c0170689001600b80048717005c1c5406b802e01aa27dc0171ad1136600b8d8089a7007c33f40ef803e03ba16dc01705b5041e00f8106867b007c19e42a3802e0a8a268c01f0bd5023e00b808e83b7005c0ed44c9803e4d4212ec01f04b912fe00b8ce6896b005cbe644a5802e1d4a248c01728c510d600b8434887b005c21e4485802e1e82240c01f263111ee00b87a88473007c11c4479802e18da23bc0171b5911be00b97de87ab005c1ea426b802e09aa235c0172cd511a600b878088cb007cbcf4463803e) (ReplayFast.packedGroup 6 0x141cb9281c90535016601c80c709e61ce40488217027a1c4403880590072115a02cc0910e72085c01c80c709e604f438887390cb601c201cc0390a16024439c873300b20dc407180cd0195038e01c80910e721ccc02c8371019a140c24180e30a1603a44fd87390122085c36b832d018e13cc15683272736137407584e514ee0edc9ce88a72556568ca6f886d079e31b461f80ef01ce267a077cc3f17665c0c31c40eb965a21b459040e98e721ccc0639209203a495c03081b113f6458c9cd85392229038e24d8038819b101c01cc03900b30244238805880730244399873904b6481406386a50e7212b401c8180818f024439c80e9012e258406380ab094e032c83d854b0a7a40bcbd4908e8197195c16d83890b1615cc1ba89dd0629031e04b871105fe0cb406580e900fa0b3c0b695b52cbd024604880b1003202ac59580e9012e09ac28180e90056025c03e823718c2316c4da928512b2162ca338c650ec6319a058c0970906032c0fc8c608123087411f809113f60cb41938c3d181202c411b8483055a1ce439987112eda316c7a6962510da1bec357963d133502c604880b10a0e1c82058c32d187a0c9c4fd8091016202f638087390a0e087439987111e9a589405e81750082381427f96a90296258a05ec02b12c243449ce88ab18c225ec9e9861481631ce40488483047e08740c0813d00f219f423f819d0f0a5e7411680b10ece0e7a058c50709da1ccc38885f52fce498c921925b12ee424a048c9fb0122087439c80bd016240f4b7a907a817b1ce439992472dea458a058c32d187a0c9c00c850b0122140c10e87390e2202c48a98e371812316c11b85110d5e0b9a058c3950e661ce47b28711139e11547de8901258a25ec890814b2186456a048c019043a0632038c4ad1b3a0bfa02cc96101d21ce4399871100b20bfc10785fb1b39016639c896101d212ea019c0d10e7212b4399835f01b627ec2fd805900e21ce41af80db095a142c2418733006617ec43188a900b2098401a829e80b30d7c4b0832d0bf2077cad8806300e6142cae7875707da564c404962d28fd00ce39c873300b2018c2fd83c1059a00ca02cc7390e660dc4841928b00c202440d083c3219900ce02c81ab00662cac10b8da280b343341b889610bf602ec08a4053860200a41ea403f818e143a01cc4f5195a4af424f939707b20882016d05b1e7a113c00c919f01be093c08486f70a7a417c0a98e270e9a4d949f0961d1bba0bec9794017802e0b84017401780a60514898802f23de37bc09691f1002e00b48f4803920b603cc167916d016200f402c803f1c560c1c45394ef2556019c4c091e72326260c09340b186aa381c0714059a3de03cc35784431bde0a3401e8e2b114e4aac450873d12c203a419992d5008a006c01180bd0182464c4b283cf069a56d407783b3081e05c201cc02d005e014c0a2812d24e247c48f486af002e44c46f791ef059e0a9c0e18e371d0645b445382670cd24a3c4838f211db626d402c93df056900b600b8053005e051409691f1226237bc8f782c920b600ec01691930d6200e409480b1059e0a9c8b6843b114e22ac33483332556275402c908d23ba479c1e78439086e510c25084f5295a2d12058c12d23e21ac4164905b226237bc8f780df03ba479c3338059888200ec16782a722da229c033828f25564a3c44f82b70e7a423409d836f2a8100e609691f10d620b2482d80b322620c1c08082f0805b014c0a29131005e0b2482d803b002e37bc8f78cb702960f7c8b6830723ba19a4a77806723ce128423e91ed01be080c058401780a600bc0a2812d23e244c46f791ef01d60b2482d803b002e011c01e939d114e22bc9478875005a464c65b814b22da0c1c33494ef056a00248f384a108fa47b406f92c2805b44c4164905b025a47c48db8017008e00f49ce88af10ea050401d828d0059005e164905b236e04b48f891311bde47bc0e688a7115e03cc43a928f0592416c01d828d029200f40a08017232600b6059803902cd005e164905b007632dc0a580cd22da0c1ca7782b500b2479c01684a109ea3ce4193801682932344164905b02920c1c0a591931eae0da48ee414980764ccc8c98cb7269603348b683cf29de052402c812523d5073609681ff23e103ae02991b7005e05148988def23d203ac82d97e123260a84029905b114e2584029802f01d24aac4c08e3d060e4774207833281d7014c0178145025a47c48f486af088646dc8988def23de0a3476c803b24e202d40ff88a7115e22ac483887512f63c8407580e52aee4b5c36c80ff0f46099c09187150e263b6c43c81cd0cce1d0445041ffa73a44c20b3d1ed03ba479c220885500ce059a0f5c4452e22187a079c66902cd038e8ee91f123da1f1489891e9257203cc4bf40b180a600bc0a2812d23e21f14898803b1bde47bc15380e3115e22b4455887511d625ec0728e1f01621c549d4840083cf079c1434167859e45b2096d1ef025a416c0f58733038a026c1b085090a02059c341876302f107ae1e9836083cf025c2df414585ae00ba029d487005f05147f4802f0bfe3fd2017c1451fd200bc4b68fb2805f05147f4802f29fe3e2a017c1451fd24a449ce88af10ea1a747f9802f1f9605147f48053007a079c7f8803989ca00e20f3c69d1fe600bc0f3939d1152213c32481451fd2))) (q (ReplayFast.packedGroup 6 0x18c24b802e80c7120c00c84f32eda0c9c02c80390e72018c0388b210aee0e6c6068c0105f24f72038c483003213ccbb6873904463672031c32700b200cc3c88c1280b300e41398019064e00cc235805900e25a4443e8879250a237498e88f500e60e6427982ad13360c343f887f905ca10c4031879118e1018e1f88019065a1d8c0318c732e064f04015852d2cee0cec5968335070a307a039c9b90f9e31cc3b18c7080e3125c01940598066125c37d801908d600e41398327065a1cccb48831f133621e494282ad263a23d4279940907320b944dc895d0f9e10b41f8805900e2319c99a84b100c614a464140718ec60dcc63284b11901016624180c680730cb401c8c3c807f0de413a803f092e26d201fc8791252122c9eb4039865a0de41938c05003230fc24187330b7e182401c844704360a545938089063e137426d96332d1500e624180190b7e18241968379064e301461f80330e6600e410d827f052a2c9ca13808910f20c7c49484af2d164f5c0f185e7090e473c54b4039865a00e46248483003216fc1bc8327180a30fc01987390e66258427d802b284e21fc43c887b18824c744948891264a50249eb8209055a0b94230848f185213cc294960b01521ef40f6834e8073120c00c85bf065a0de41938c05187e50ac27d8657284e21e498e8929264a52cc156968b07fa13ca00cc32d0a06141c00c80390af6310a01cc0390a0e01c4644808100e2016401f8507064e00cc3b180731776195c5fd80fd0f2212e2039c5030ec6141c1798073292502060388507071901ce03983270e760f040ba8279003a383413d84f3031e1f6cbf640718a06006403885870102020e3b18374810300e41cb407180b2140c00c8327006600ac03883f1274e4bec47b85b9092e1624440811f11f603440828b2080e3016401582f30072140c00c8507098201cc3b194930782383202cc03f0072140c00c8507064e27ec395832d006607c41ed80591062175c521899f0c160fc41f9839912ae2564490928500e203649fb95cb2e3a162428b8c151642300c07c807d092a05843b187b3103613a49b6824d0a6e12bc34289e880e30e5c1b187630f66109429b94eb0bdd0166283838d0072141c64485070ec601644158c8680b30cb43b1850703e20b6c193805907e2580460787b301fa14dc33d85ef29d65baa02cc50703e20b6c19683db007e10c447b85dd261100fe2838c610a06141c00c803900b201c40cd803f079a161c1924071865a30f441882770072140c00c83270066319c01f8763073210cc2c388f7092e113464c403f80e20cb419385030e72141c00c803900b200fc61e89fb0e5613cc10e80bd277606045d8878510365c5c1ab96d080e30cb419385030a0e006401c8059007e30f44fd83c1003a13cc74b80bc80b32cac2c48d3b0ec6592a01cc5030032141c01c8721078200e401f832d187a140c00c8507064e27ec27980bd0302007401593d318c100fe281801905ba02c201cc50300321ce4283832d0072016403882dd05e604344b0803f125501c602c80390a06006439c87330e22020403881c909ea05d44b080ac81030f0402cc503010100fe01582db27a6111a01cc5032f5900de16e8096806700fc01b8091007211c42538032807f00dc39c803905ba18140484037806e023c048803907320cb416e8c3d0a1631844cf85b90a3e074201bc09100721ce4399803f212e1cc41b8821720f6142c16e8f990e721ccc84b80910a061b5c82886b1011e1c442a58037205e08a40ba80db065a0f9402c89fb2079016640787bf2ac500fe048850300721ce4399803f0dae085c041403f811e024439c873300b2085c27180b5093648148d1803f273a27ec8a9403f8122140c705849b0e72128480684830072229c45792ab10d2568c183803f059a08b48be807700be2d2c2cf90fc816b0244399873900b2142c26e84e309ca023c2418039019a110406592052362129c16a86b10a3e40648af80b500620184324939d295e046c08c88a7034a4aac42580b7059a568c10a9189061624c42788e6e819b188c91840cb8e72016410b809100720754048808f0072140c948801314a2133426585e92ad5016604880390e721ccc8d980590107144c12d82d50936495c041939b2229020e03087330e72458c0488483035614e202cc08f01221ce4399850b00b2481425385c10a3e4e6ca328082816b0e341c485732bd101660488739011e142c05981f109061ccc05a838d00b2407401880dd10e2218c2bf8092816b02cc148803905ba035c39c87330122140c70585b9095e120c01c901d023604641668327045a462c05a844f0b8216bc273925724c2249c0f581471d1e0b2c27740b5a48e12b401f80770a962d2cbfc408f811e02442858c61005600e41cc832d281e30f2047c039016a0b7404740b58122120c01c87390e66085c289925f04b6425c16a849b016a195c018916324ae0a34653813b2bd2108c2a793e124c1023e048802b0072023c04885030dae00ac28580cb065a111a065c7390e66425c7cc837120a241ec35880370e721ccc84b80910a0600e438882d5065a40f41bc8c3f188651c440740c787825faa048c03907821c4417f835d00720f04040c71101020bfa02cc2dd00731c4401c82ff018e13cc39c873300b24074267848d24ae01e4bb681810796) (q (ReplayFast.packedGroup 6 0x20f41d2817318b21d743b2834b03d20b8409c883d02e64d0c17c81011f4215347ed841700060bdc05441178022006c04c83ae821b0c1c054410987ba08e2082d1552392234c920400380061192080c0030a3903e6001830881e7000c08440ef80060592075c0030f1503a600183c481c7000c0e240dd80061baa06bc0030cb1034e00184d8819b000c40340cb8006338a063c003096903160018434817b000c23c40b9800628ba05bc003047502d60018b188163000c6b540a980060cca04bc003050d0246001824e811f000c69e408d800655f4237971908ed01de3f4808f11c6000c0468077011e17940c4957d06420cca047c0030122023c12b84f909ea093c0218077011a1fa404b83332bb20c849ad934706a60b8c05580a3013a0a2c5db40978776000c3f4935904961f7c74d8a1704ae13d43b185ef0b421492048c00304ae093c02182d712da263a047c0030fd2092412b8ebd00ee13e4026800328fa0cca03bc0030fbe1f4c301850d00ee0d14a158257098e0b1c04782cd2ad1023e44e821f039501de3ef87d30c061434048808f0006183c2f2808d02aa1d9c16887df0fa6180c2868287099614c400980772522395a047c7df0fa6180c28680910ec6023a048c0032dca095a047c501011d023600184f7011a48da047c00327920a1cb388ceb2ce902362f282568113017c8c240858da2195c1cb4083892e19a402f8a050d1502061cf86cb069501ce001825680e30e741c74063a086105a024c81f18c900fe04681c8803b00747df40398dee005a01bd17516ae4462019c39706c60fd41bc40318f22085a00ecf8509ba3eea00cc8152f81000e1968711006e0bfc2858003188600642bf8b2680330cb40018711006e0bfc2858c4300320c9c01c873b0e72007427983cd0afa311a00ec37904ea30f46028c3f055a0b34024886d264a311c467882912b6220430584db264d000e01c8711006e0bfc2858019064e27ec39d80330e721444001801d00620e6427982ad009200fc13c81752e5e04cc316403f8a2200ac0318339065e4c94466803e80c700ac288803f250a2334993865718b64c94604404987720e9411997aa8063106c97c899f11ee23bc440892f009200c41e683b9074a08ccbd581b880934be447b892f133e0ce4197823700e226ba018d31d0b725a4499380d1023200c4082802b0cae05e40fb80d318b628a46048571047a4f5c9928aa9030e1dba00ec0030e2200dc17f850b00720064636838d18c2007403988f711020acc0158633095631e200ec711006e0bfc2858c61064e303c1c6801918da00e4196839909e60ab499288cf11020acc0158633003a5baa001c711006e0bfc285851100320c9c196800300560124636838d181e3184599806311ea01cc07394212d5e322419d88b7186501ce28884332ade209464387631911018e38889fb00661ccc942892d284e26d4a5993d709ba135c513915503564e6c8544049800600ac01c8019064e018c466892d00920ce41979325055a13cc1cc823700e352cc257940d062e58444df83968093018c9428019064e012499340639062000c0158711006e0bfc28585110072006419389fb00661ce4399895911ea182c9d392f90f220e6407382e30d1a4e3c156897312de06c4458897b1c363efc70f87c50e4501264188711006e0bfc285851100720064193832d00c6035c0388049073213cc156807309ba136c3058955263a02042ab93250725020601c839909e61c4401b82ff003227ec01987330f122774346939512e225cc43488b1054a216c8ac407380720e6427982ad00320c9c196827101d60e6ca5182b1299d012641885110866267c4df88f709b624bc0248c15296631ca038c06301ae20c4001802b0e2200dc17f850b0a2200e400c832713f600cc3999691250a256447a87270c164be426d84e501ce2ecc6ad8fbe80c7000c01c8711006e0064193803318b6302459586fb0b161a344b8887500c6075c4cd8399055a13ca031c0312946540ca5940038e2200dc17f850b0a220064193832d00c601c40398003007e4a1499380d90ec64332001c1f118da28dc6078a3b18c20b6c59986fb0566021443c931d12524c94a0494b327ae061435a80b9037a000a039c1f100e6303c64482db26f22392039c1f110624f4c6338c150cae1774235946e80e307c4388803705fe142c2888019064e5a4494288f5278200fc19380192d2221e498e8711006e0bfc4b080390a1627ec01987390e6631b46078c6105b60c7c9928eb71f3612cc4bc95d2807f256441885d30c1500e6388803705fe142c00c832d00fa02ac179802b007200fc031c38d07124f4c2c58083072d00fe19680190e2200dc17f850b00fa02ac179802b00720f5416e83272d224a144ac88f5278200fc3b182b118e6322461381d6807f0f5486681171062596201ccc3f06f2310c61e80ff27ea27ac62488290ec6311a01bc019064e0cb40198483007201f416e803705e6031408683010056018c61f8c05007e310a031c48300c65a4494288f527825bf43b18a8118f5018e1c6856f062a2a042c3837480730064193803300720ce4197806309e60ab499285c5119d018e01c8063079a16041ba40638072160c1c440598b1a0dd201cc03900320c9c02c8c0b01fe018c1cc83c1164216340448c1313721d8c60a40638066) (ReplayFast.packedGroup 6 0xec405280b78a0202da056c08f1666000459c838907e2103c59382950e5d023e1c48275011e2ce49c786d10041023e04780e7015a274459340b7819a2ca2056c3230712274c4eb808f04ea20b459086f5161a2ce405484130a6a2cc42de885d0a822c92053c2c90bf6263a047c609071201cc048808f0da22ce40158311164259543048833032e3afa047c6090712195c0488073066200ac59085d7076a255c49084eb095e22ec2368ebe80eb031c77a403180864d0a016c017005d008e13382ea80375c04b3d401187921e0c42283c906460a247bb88b50f1210ac00096312c8a03dc011804326860b8c04097ed1426004400d821906d24a4425f8d9d095a3d9422c80b5195e00b446f903e80470a2442283c905c23ddc45a9645290e3d94b1883690dc601f401c83a50816100cbaf879f0ed603dc19185b905f61e2421580010be6033c5ae9151095e1684261802b10a2126446f826500460e5c60a82e718e5008e07188210da230b460486f5052d000601883650062029c30788370fa64e6c011814f070202ac0cc931500860002011c0a70fd222d4018807700da50ac3b3875f06d6008c23d81330371008e01880a70c1e0dac1ad942b2b86390c3f488b50bca530c9cd87d300ee1d8c03685b90a02008c1708047002e08bc0f2808f20d6096c3c8937280471d7c3b380770372008c21380430959008e01181b880db1f940534031814e00c416a812f0dc602dc03685e507de0d4c1e782df06be0e1c3df8075015a191407d853f01e903ee88788d321a903d6848922703fa1172056d2610a7e445203ac03105aa04bc37180f5014e00c403685e507de02b40978077070e5eb403a40f5816e50ac053803100da17941f780ad025e01dc1c3848300ea422445688eb0c920b7c03b821706a6564412983ef079e04bc1af8763070e1efca4380b9267a157c0af80f5060a041ca9283ff01b240a207ac2df06be0e1c07a40b7a856029c018806d0bca0fbc056835f025e01dc16a8387016e40e2056c76307825f62036c031014e1d8c2f285b9285602b407d92912f5a02e400a8501219600ac0718c6518be30b462d88270de6166c62e950f00d903ee05380ad285600c42f2860f06be1d8c07d8305241e0444b9682dd296103eeb8b8c65255e5f4a056c031014e04bc16f835f00ee0b541c3942b023a41ac16e825b197640e47b29079285e02b4a4788af10d2167c049854b01f6017403f865704ce07cc6e88246823b00c4053812f05be0d7c03b876305aa0e1c2f285b92856521c94897ad0172005424190cb016e03d41c38107023a0dc475b9525205104761cc865702f20d8c071802b104e096408e41079f063ea426e8fb081eb03d4103802b03fa14fc7ca40f5835603d429f926116ae494207ac1ab042e523c5ab88af10d214fc0498657210102de0db845b175214fc81d40759976041c428406d8776023a01bc1b7040e036c090803680631b1405380310ca204ea018c06d034e02dc3b186c500ea2ae43b180b7014e01d407a806d0fa61b14018956905ae010c15f812680630d0ca1580a70fca1d8c03b87e90bca5cb40188110820f421c317403192c241ac9b980430062214205bc0f50d8a029c2f2942b1b66044405b97bf0ec62ae205bc0770fca02da036c0f50ece029c3e980770ec61f94362860f106e50ac04b85a7020e055438481c702222e443c2806d016f2584b0e406da856044405b942308a201b4341932281eb029c03b87630fca1b14307942b01ea025cbd6810702aa1c240e38b91007a1e140948b4881eb029c362804301ea04ee4b694870ebe1d9c03b87e505c604ce01180a881eb1d8c01e80a701ea50ac03b87e50253258465d4127906e0664bd240f58d8a069c3d340b989365eb2053c83726d603d43b18b9101ea025c05380b90ece20dc3f6839f0ebe50541b984752c5903d607a80a7017220dca089415273e0dcc4718763285614049b589610366049a07ac0a701721d9c41b87ed073e1d7c47186512f5a126c094823081731d8c9b781832ce1029e3f3835f106e4dac05380b908221d8c55c83572f4d029e05c942b01ea258406f8651290e029a07ac11106d200f205cc837026602e49b5876308222ae400b802f285610442808369007a044407181ab0aa22cb205cd7ad027604cc3b180b9028a20dc3ea8603055a0fc4162832326de143407a8707059e0c4c4e5813d0d95051641b87d50c0604cc09d82c506461d8c41b936b157104ee15d8411015104ce15c8f77015104b64828901116225ec096849d2412523c89e412d9af2465a094c2bd0151023e595802b02d230f4b8b8585011e0c946678156824f00ac61e97d3011e05e46998cc9105e171c66a4119889e067c22984df1c6244e200bc07d002e14f42a38039089e0b5c0c184830156027408c913d240e480cb7a966d1c4e587208cc07d002e113c08c8127246a5bd4b369136824f01f400b84d51c860b248fc411980fa005c323844f02325bd44e7961d2d2a0496713905e8233011c03e8017089e44dc0cf9033024a33cc05781ce8203130c03940819d2e0312011c33f249a0c4c0404003879a000a007c1c902ee0eba001c03f050a000c00784d080070b5c41e83a5050a04e43c481a118b2008c08084a9000610ac96e851905c259047b291f5219e24ac01d88de82030f8c0c9952a8007)))) (q (q (ReplayFast.packedGroup 6 0x5410080cd26f9005694880150c5217ca067c03906b607241ab80a911c6595401c81c9008902060d08081015102f699a8432806f194401c829d006e026616c820680ab010c1a9835b053a00e402a855b06ae0b8c15c8dfb066a02640e4829d00720b8c15c831b057a0ab42ad8323017a060c3f78ab90062102c03280590d9502f6071832b183630ec594966514d6236c1be40998072015419181c909060d5c14e874f007201542ad82e3057237ec15d82bd1b3a1fbc8df8ab90ef21c6473d97050815015602a83bb01510206040867280ab0d6c1ab829d0086015401c81b91d2e02a447184ad012101561ab8043007202a41d3805500df0eccb2a406585f6566202cc98f00e500e602c80ab0072053c02cc0391c7e026416e8039008e01640328323051222d4207850108d1019603280ad00b20b7403e802d01320004034c5010f4e038c21783930296097c14a86d10cc90196170805905ba0274241809900020b3c01c80470f1208e4008876526861d741b4835b0c5602a40f280250942132436a80651e26391202cc099059e0b7401c84911c3201ac037806900b2084445a4059859e0b74054848903ce016406788bb01be03cc0984069892201bc034806b002211ec13f8813017a079a04cc2dd01320114b2a40998122027416780390152128403981db022602f45d3949709920a2c14c40959f42076201cc2dd0071011641f814c807301142538038808b00e4055804481171e449234045807202b41708183053a3d9403e802d09060b3c250804501160fec454884f0132152c2c2809501d603de000965481335bd43b180112ebe25842fa854b0415022e045879102f9011601c82cf015a0b840c1829d1eca01f4016848301520c1c04c83fb2dea22a442780450a96161404a80eb157200043af812b2e5501167d080450a965fe4ad797f6819f02f417b95c681330a747b2808b0f2206b483b90ae812b42dc5ff9114811706b487e4039a87a00e202ccab90e8a02f201cc0910072016423380ce80b3024401c828502e6000414e80a9013e0b3c04b81132b8e018c1b6874f0546022a01cc0ad05c20a740488001012a00e445a8323081e05a424480e300561b94a398059065500e614e82e10122025403e8099157200e204cc095059e5a6a04ac2cf1e72119c008883d05f21d9405493e101ee026413f9485028e025cae380bd224e025204cc01101520b3c056846700020d8404b80992b8e0c0c0ab85428133025c17c883d000217cc9a1879f0b4a37a41eb408b86da0b3c04c809f0152022c0c081471366202c5d34181815206441c58b511ae105f60e08e4482db10541a2836c828b108407e82448287491c0a2907a8247419c999919a804f03f441083f7004e048c43d89690f91009e1fb80fd0842208401389a50f91009e44b82410346009a07ac1c9195e02b206ec32302d1035e0f88960818b0e349578c430ec6321c07182ad018a02a40638c212dd629ac47988dd06fe0e0c19a817d059a0b3c189961727125802062c2ad071a4abc62182730ec6321c071809b01ba23cc46e80a9018e0b34189830718425bac163919107064794897933304864f2a040c0a9009302b4024808125b90126011840d18f1008e011808f05120f1c2069453015622d40d38783009203143189598809301241e388b507e202ac1448117034e05a4422850108d64dac2dc817312c200ac07180110d02055407a88270d7612bc4c687351cea0cba024c0d7116a00440c0814280470044000816908422cac0b98501005611ac0718c67046e3194024840d28a61bd462e8c1d0eda062c0118181185905a60b480a902da060620188e282f306ac01641698152303c0bc818102d2020460382ed0ade3032040c6a707723ccc055808109a505a60b48181981e15fc0564169981e05a496e80a882f3303c2be8169193505c63d29340810f1b44134808682db05b4590817100220bb46068567181d05c6601816d164205c40b48c0f01c6305419c817300561c146044171a55e2c820b6c16d0afe303a0b6c0110b0a304a0b4c57d1825059e0d885b082cb22dc1cd8c1682bf4694b7a9122829f053c0484157932a5af20aac173000235f461b80e306ea323c01581538e0a31920a5c0e3072e3124647871718e505260638ab8828f3db41b64145a666468a09dc057147904ce1338265071104a63ae8610824f0f04056412180020242022c04508924b8a08eca77015903ee0548403063903d6bf78480819b06c4056406d813601b41b040bb92c202ec20783e9044a05d4b2a40b792c20c8c0f084050ffe0fb46b28d93074255aa056cb2b011f038c04780ad016e2ccc5938011166d02de03a8389016e000406640b7811e2cca056c08f015a000459940ad816e02b403a8389019b00ac9f18b38816f023c3688b3300022ce2056c827071201d404780b7019a2c6c9d980ac819b00041b0838900ea195c4b08043212e1e441dd9064816f01d41c4808f16222d840008b6726620ba44d28dca815b0c8c59f40a5907a605203ac08f07122ccc0008b3910421b4403a8b3700222c9c14a841b0e5e0fc49c183c306760bec5918b2f077e1dcc59887a305a61bcc59685010ad22ca203ac0ad0f12023c599800116721b441c488e3164e0a54052938300ea0cdc9bb80b7165901d61cc8075157102961c48295164e) (q (ReplayFast.packedGroup 6 0xb8c07180b9060e156c19182b9083e02dc23083690196012c05e9295015e02fc951959f07ce360c8cd91a3232646843df807f0e26022425e84fd0065032e00680672dea017c01a90891152213c4578875114e234495588ab0c9200540a1812301622754079918d0f221d640d886170012002c46f80e507e60d0205ec0ed2fb902e614e800d00720b8c00a80a9016e2ec474b817f0a020ecc8d740b78072019c02f84ad1895019e02180b70906017c01a9089114e4aac01d800d002a00e414e82e300ce04f4189836904a2124c24b9239234638f48e340b780be00e40218d9c81634154177904c80ef048403b40898e2a128c0fa407f8d5a1f046c14077962e0bfa033c483001a005401c829d05c62ec46ce405fa73600ea02ac55b02d1014601c8043099d013e8a8840a8077003401c81c902ce02b2006c365007200ec1c3804f001a152c7d8404f86ca003416f838700760b34027854b2229013e2a58f3f216d00361c3800d007200ec807803507760a7416f82cd1eca491c8bf812b24dd00ee1b2803a800b02440008004807700341e083c300720a740209089115e240c01d804f00a20d7c103812f00aa017c26a854b001a00e47d68fa91a2a14aa02fc3c106ba5692028c039001a013c01d835f040e04bc16f900d002a3f646c580d107520f041e183bb07320b347e18051011e161405840519656032c61e826f017a23dc47c8881023e1aa4194819b0e260ddc3e081ee809f013c2a58015053a00e40068041211200ec027835f05be0f041e18387060a0144869812f00aa4444beb81151a2a44342908de521890156457890309be1f14ad28b2b0b1a3502028c29d007200340209089115e240c01d804f059a0f0c24a89531e7e57dc85890b3025e55ac906404f85be013c01d829d007200340209089115e1cdc00a81ab00a2471c06b855280a30f0402781ab07120a7401c800d0082422445788690c92461402d805d00be01fc1e08133009e00ec068800d059a39f41af917303e6091a027c00d053a0b7c87e803900824224453928f07760b3407b90ae807700e4006835f05be00ec103804f0a9600e47d781fb1f05013e01c80151f4e3f647c78f5703fa3f340e185490a56401c8ea900a80770b7c01d854b0926273c166804e80770d7c16f829d0072003402083c1007606ac1c482cd211222bc4348737002a014402a80db0296471a02ac1ab0c92125c8c280e100fe07f48b94051a0f60224822403b86be0b7c14e8039001a010484488af1206229c483928f070e0b3401d404fa05e3cfc810403b8c92005418290c9204e43f47ab803b2a4a42fc183969321ea3c8487b84f5298100eea9d90af2fee4a7a01bc01500723f9480b8e3d1fa9004e8d98ae500a90036a7f8365007200343288013070e40741af82071f3200547f18f571fa64dfc0e18de52029004e1b28015007200341c380131fca3e6c1668fc92c1a0d7c70d88a9109e22bc39b82071f6207f42a997ad09061614503401386ca00dc01d8039070e0d7c0068e1b115e1cdc10382cd07860eec00a804f00a23a9426e97ad0906004c0838fc703fa154c2c2852680a3003470d88a9109e191416683c1078602e45958b7f0b0a02da01bc03906be003470d88a7109622bc16683c107860eec7c3803706ca005401c8f89053a0a349338f830cb60504bd680b91f22004c02884830882019c7c9953d1cdd014608890cd0426287a01bc365006d013e01c835f001a197a01bc0390cbd00361af8651070e005401a803701b60a7c4578737001a476c84b814b06ca4452006c651006e0f0c1dd800d009e085c009c65b252201dcbd680132ad6133427b85010275013e1e083c32fb1003601a865106be00dc14f88a710964aac06d82cd002a013c006805109ca085c31194e1231246c436b8061091a19aca91400d86ca19441af803701b600d414f8649115e013c43a8235020606ac00641038ca21bf4888404fa1260d942a4902e806f0d94027948f115e21a4453928f0c8a0b341dd8387006e04c405c8102806f00541af804f291e22a442788af10d21cdc453928f10964aac3228035059a04fc02884dd2f5a02e42418351006e5384089814b835605aa089d0b122024304089953a827f523c454884f115e21a4453884b0c8a00d416680b92d560d448c29028826341240449030809f0d940274113860e5332027c3c10226196c01a82cd0782115c59580b9090616140274103820603dc85b9183028211045ab85332c25040e454884f114e4a3c1c38399002a43548b491d1292254ec2208b571fbe584ca23826d020604fc299412b914e4a3c07b411383562caa07bc10d2a7503ce8c995a323e102de01c8a070da63f1202ac96524bd013eb7493fd0cce42c200ac35700aa005402780f3016e02a407b82cd0752044c13f959d2aca10a49348d71021e189440591ac8227033407bc29d00aa0d5c00a80f3016e02a4328803905c6156c15e835b0bf650fc328816d0e9e196c1a591512ad502de1dd80b701763a6c13e88011efa148c3a78255282633da079c961002b0d4c00a40cfa66216149dc40cd87860f04b2a401586ae01543288039053a0b8c1ad865b002a0d1466183e90152031c2ad93432e9a3f840a34015853a0154328803905c60d6c32d83570392033c2ad82b9002a03dc76a401580aa00e40e4802b0ec6) (ReplayFast.packedGroup 6 0x2400a8029015202ac16780a3094e0b5c04e8763083200cc7d080a30942076401ac3ad1d7d00ce00283690eca1d8c054894305f61ddc24c972d014a105c7e7833c8053005416780ab01520024014800505ae028c00b8357157202840ca80710722043c5da810b102251ec754934b20725932014c4a7002b0d9c00a401d82f200f200ac00506d200240d3811c80271904041400987760b741b283c1078659c4002812705aa429c00980a907820f0c1668009002a00140ed80730892029c2fc88bb1f6e11b4af99276802b001424180148013001416a812707860b3400e8fbf0002002200ec0050906429c00ac0a9060e06ac85490990c8219a4a9d928f12d616143454013819a049c002800101520b54009865d04fe52141af944f01320234ae7845b03560072009c00107820f0c1af80cf0131003600285152296138c81a400b815a00262c280ea800b01b4004800d007200140178015053a06e4021800b002601e433e896106f600a41b6815100ba02ec02781488053258407380ad01c62a0c2079069018e03c2009c00b008600e401984ac80170a740068039037200cc0048005005e00540058bb106460ae44b080e30052039cb3280ad184e0324028400b853a0034004801500160db402592950012005414e800d00160db4025959d000a00e41038043006636740098f650542229c9558077006d002e01c804300663674004829d150625840208415016a002a019d4ff0011004e0068039000a00bc14e8f651b3a0a84b7a88a9201a4014427822a8013010c036829d001a00e41718005005e005400980090352229c4578907120600cc241803b02fe01cc9ca832300ca00d201dc03909da13d4a1795a5201e06fc7c74033801a00e4019803f012100d6ad481488067004c14e800d00720b8c002802f002a2ec49dd832302920bec9ed4013807200246da81a91b3a12b400588af1206004c03b95a4802700e46ce800d000a00bc802866d201900269cd800d053a00e4002802f002a0a341b681c924ce0a7c45388af2556038c056800901ea41a41db93330166537c18380a90822103c015813303a602145168237026e0512005c00d00720014017901d0cda404a004c00d053a00e4171855b01f500160368043006a00ec14f88a725560da40058005002a0024025959d00ba004c02f829d000a014401980091eca00d414f88a70eb2016c45788690362024c030843f01a222a4427828d25da185c3c886ef0b26237a02ec04b018603b49c3403380760024025800d2b3a00d414f88a725560da402f8005002a47c48f280810a8e38c490340098076017c00280090066018429e805d04b64814713926080bb017c14e800b000a01440198f65006a0a7c453875900ba22bc43481b1012601842a3853d087e22a4427893d08c20a3425192ed0c2e1e4437788df197256344c385550b1d018614e805f1eca00d401d829f1152213c457893d10d20014028836900160024923806101164bb4a0f81b127fa153c04986630b1e173cac640338076003402f8009000a037c8f8961d0a7a389c901400b8086001401c805f2582002401d8035053a3d94256803324de22bc434806f0016024404b800109da31647218fdf0bb64952005c035000a00cc02f829d1eca49bc457886900de22a442788a7109600e425680090076019c00584e1012e13b47ef81b524aa14f4713925080c30a747b2926f114e2344006803905c600548e49213020a49041e88e53234a0dbc2ad8e968017212c01a8015248e41f491980612c26535c06a854f283e01d2004c04300be001401a800d002a00e414e82e31eca49bc45388ad11524aac46888e1109e01fc26796f523e247249238759011606c430b800900164ff41d183410c320dbc1e78e9705820c1c178815e80ff00d403f805f053a3d9493788a9109e22bc43488a710960344002800d00723d34b7a91f1248e48ccb098abd2a6e5414b1181af0de603fc3c74081a372466471e91fc80ff017c0218005006a003400a8039053a3d94267926f2dea229c45788a923e2472483e924703621d643c888d110d221d442780930012002c02d805d0d1a4ff446f8617023603941a081350cc6263465c4075a3920a4c920406f90b6495a019c035001a0a7c454884f115e21a4453884b000a4824322803280cf425c75b8351210900ce904835123ed00160338033006a42244578903114e4aac01d80052bee137c037804b0176567472192e3015202bc06183072b3e46aa037c067008600ec1b4829d001a00e40dc803300be01dc25693970cfa01d4191806f0e4901d601c804300be00cc0338005139e00d484488af00ee12b4230803b06d20a7400681b901c621a445392ab0c9200540548307062614f403a81b10eb2024c04780090a5a22240bb816f2b3e13ec1f3845f20964fe4617407581be0494b0e4005801a00cc071805f0076001402589611c864a540ba807503622ab2002c29d001a00e40dc804300be00ec01980e30da20014256867d06d201fc05497b700df020445a806e80ff00e4021805f007600cc07186d1000a12b414e800d03720da401a9089114e4aac00a83070626048c05895a309ba03cc8d081b1131e32b403995a9011d019e24180330076038c3688005829e0012019c04300ce5bd402f80352112229c48392ab0076003400a8039053a))) (q (ReplayFast.packedGroup 5 0xd6c0dd400d88c2038c12f96eb084a182c28b895501a224a422f92890811002e00383c10122069c1bd8381013600a43b180311e660d6cbf383eb0daa17d401b4009a7b60be411340078012010c00680170026001c00a80e300160aac056801d274212b428084610b0a0dd462386ff18e1002e0c18001001600ea00ac10d000e004c0a48ab905c6019c15582a906b2005200bc0132ca90056050802500e1004e0068007021a1e240c186a7002a1d8c00b82c7003600b4010823906d60d64032801d007a4e0c06d91e5002645aa010c00d003600b400b876306d6059c4308b3329ee2c9a00dc017058e0034003801b128620243bb836b0d4e08e452d82fb107a060c086896d095a5e940398429015a013458596bc80370f5400b82a9058e00340c180070d4e00543b1810d0062006c61396af0ba24fcc4aa895f125223e4010809500690086613841d06b2038c086846125123afc239846d010230fc0b28b2c802f00340c180070d4e00543b1810d00aa03e40108017009e102c43081010bda0142010c007001a1a9c17182fb2b321d9405693a100dd005e00686a7000e043404780a900aa021420e829503061d8c61380e301f25abc2e8804f00421b440b18058801b59c49ed82fb044d001e0238007001a000400b807d00d202b2006c007008e005c55c8007021a022c5cd4007808e060c170802905ae028c04e8483059e04343c480310ec61d74030810900fe525c035835b0992129c04092e50daa3d9406d803900660034003406b86da02c41a481590daa4b8cbb74061821a0b5c16782e1008e028c0c1802900d61d743b280a9013a018475f87791796425401284c880c31d74018818300520b5c086836d00c2057416b84a700ed01ae3b180a914c259ec49c80af1dea03041ad92790daa02c2023d6710ca63ce408680b3008e01ac252806d012205ec5a994a881673ce49ed82fb27c20b5ca1e807680eb01d416b8d9c80a3010402887c5007500261c382df001102c6182854b006502be5348168815304a40b44023860e008a024c3070091025604a8168800b001408c406380c605a2053c005036d01360268168814b0c1c07440a1858605a204cd23d02d10096012816881272e9c0b4408f863205a2046c0051f71022e0508168811337d40b44085a8f605a2041d5c702d102060f2816880ff042c0b44079a35a05a203bc005093101d600290ce80e741b40b4406f800a29da036c10f02d1019e1a3816880cb26640b44061936605a202fc2f502d10176002913080b7001489d4051800a44e2025c2bd02d10106002912e8077001489e4039800a446201bc005228d00ce00285148053) (q (ReplayFast.packedGroup 4 0x2614440896910be05c41b140098006038c0088375186e1c14052400781fa2aaa002c0430006037400280490342595400180dd000a01240d08044800b4f2400180311f4220fc3ae82630ef20024141813925ba604c1b4836700ed000e021800700060f0416b96ee8007001c0028173050a000408683c1000602ac0c18029262a003c171804b2b32029c32d81e88007000c00383c1000a0a1408b800b2b5246fc04696728017000c00383c1000a0a14140811702e600040868089059e027c00f800b001a180420c825d02b61b54b3980a71eb50036142828101120eac006836d028e1d3c03c880b012500360b982850002018c04180968017282c04c807b00c6017c0a34003800e00140b9828500020f0417d883d027208141fc800300ea038c0158c3b010e312a002c007078202440d3836b0016001c1e0809101560dec1c0809b00520434171805500262c740628005014e15f49b94005800e024405583c105c6026c0148013018a1efc1bd802b018e043402a800b034e05bc0bb816100a60e042568f65001a016c01d805d005e0014096929e801b174c0064013800e024405583c105c6034c00580570032001c1e0809106f602ac17197e70056031c08680550016069c0b7817702c2014c1c0809b0052120c256800d007601740028041246a) (ReplayFast.packedGroup 3 0xc1dd8003000a3ddc2dc88b501ba103c1f8852f000200ac0038397187203f40e9921b01b2319a003c003000a22d4207802b1eee16e43c180dd07e214bc008800700460994004800b00fa0da4037400b81c6208437a802d00161aecba2878d0da20a5c616400981c60dd40a98c36800f000c06e80e30dea001445a840f00563ddc2dc83f10a5e00440008007001200fc03e800d0d7603bcba2400d930a25a40058267055e0d8a004c00300220552003c00301c61bd445a840f005616e41f8852f00120034712898512d205c41b180071649003609980e316520cac61587a503a6009a005c0e3131a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39629 : (runProg 6 (evenMask 217) (s39629,get4 s39629 0) p39629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h42 h44 h84 h86 h88 h90 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),Z6836,(R u1 Z3 1)⟩,⟨Z690,Z4150,Z7675,Z690⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5314 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6104,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z148,Z3397,Z7003,Z148⟩,⟨(R u79 Z789 79),(R Z4612 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1817,(R (R Z5410 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2647,Z6255,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z317 15),Z3635,Z7137,(R u15 Z317 15)⟩,⟨(R Z1072 u86 86),Z4889,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2061 104),(R Z5756 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2840 127),Z6503,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3823,Z7364,(R u15 Z517 15)⟩,⟨Z1364,(R Z5028 u102 102),Z1364,Z1364⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5970,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u127 Z3061 127),Z6704,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3266 63),Z6885,(R u65 Z27 65)⟩,⟨Z712,(R (R Z4270 u22 22) u86 86),Z7710,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5348 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6134,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z182,Z3464,Z7043,Z182⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4708,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z1851 104),Z5600,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2690,Z6306,Z2690,Z2690⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3672,Z7199,(R (R Z377 u24 24) u40 40)⟩,⟨Z1181,(R (R Z4937 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u42 Z2084 42),(R Z5790 u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6554,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z565,Z3875,Z7445,Z565⟩,⟨Z1413,(R (R Z5073 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2326,Z6008,Z2326,Z2326⟩,⟨Z3124,Z6735,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3298 127),Z6920,(R u1 Z44 1)⟩,⟨(R u15 Z734 15),(R (R Z4306 u22 22) u86 86),Z7757,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5368 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6163,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3522,Z7073,(R u65 Z226 65)⟩,⟨(R u84 Z952 84),Z4764,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z5661,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7239,(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),Z4964,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2141 42),(R Z5816 u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2927 49),Z6587,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z608,(R Z4014 u102 102),Z7589,Z608⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5117,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2352,Z6039,Z2352,Z2352⟩,⟨Z3186,Z6768,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z6978,(R u1 Z92 1)⟩,⟨(R u79 Z754 79),Z4538,Z7840,(R u79 Z754 79)⟩,⟨Z1765,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1765,Z1765⟩,⟨Z2594,Z6210,Z2594,Z2594⟩⟩,⟨⟨(R Z270 u22 22),Z3585,Z7114,(R Z270 u22 22)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4836,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1942,(R Z5721 u102 102),Z1942,Z1942⟩,⟨(R Z2800 u102 102),Z6462,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z459,Z3765,Z7288,Z459⟩,⟨(R u90 Z1328 90),Z5008,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2238 u108 108),Z5869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3002 122),Z6624,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4078,Z7639,(R u79 Z647 79)⟩,⟨Z1481,(R Z5157 u102 102),Z1481,Z1481⟩,⟨Z2368,Z6071,Z2368,Z2368⟩,⟨(R u122 Z3216 122),Z6814,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),Z6842,(R u1 Z8 1)⟩,⟨Z695,Z4160,Z7685,Z695⟩,⟨(R u90 Z1532 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩⟩,⟨⟨Z159,Z3418,Z7012,Z159⟩,⟨(R u79 Z794 79),Z4632,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,(R (R Z5414 u22 22) u86 86),Z1822,Z1822⟩,⟨(R Z2670 u20 20),Z6263,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u79 Z335 79),Z3644,Z7150,(R u79 Z335 79)⟩,⟨Z1141,Z4899,Z1141,Z1141⟩,⟨(R u104 Z2065 104),(R Z5760 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2849 127),Z6524,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3829,Z7392,(R u15 Z525 15)⟩,⟨Z1382,Z5035,Z1382,Z1382⟩,⟨(R u44 Z2260 44),Z5987,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3071,Z6718,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3270 63),Z6892,(R u65 Z31 65)⟩,⟨Z716,(R (R (R Z4277 u22 22) u86 86) u102 102),Z7727,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6139,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3489,Z7051,(R u84 Z186 84)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4724,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨Z2694,Z6312,Z2694,Z2694⟩⟩,⟨⟨(R u104 Z386 104),Z3680,Z7219,(R u104 Z386 104)⟩,⟨(R u88 Z1218 88),(R (R Z4942 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2099,(R Z5802 u102 102),Z2099,Z2099⟩,⟨(R u88 Z2892 88),Z6559,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z579,Z3880,Z7458,Z579⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5078 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2330,Z6018,Z2330,Z2330⟩,⟨(R u63 Z3139 63),Z6740,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6930,(R u65 Z65 65)⟩,⟨(R u79 Z742 79),Z4356,Z7773,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5372 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6176,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3538,Z7097,(R u65 Z237 65)⟩,⟨(R u84 Z999 84),(R (R Z4788 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1918 u102 102),(R Z5678 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6418,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,Z7245,(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R Z4982 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5827,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6592,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z615 u108 108),Z4030,Z7595,(R Z615 u108 108)⟩,⟨(R u84 Z1438 84),Z5138,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R Z3200 u58 58),Z6777,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z6983,(R u65 Z115 65)⟩,⟨(R u15 Z761 15),Z4568,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,(R (R Z5391 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6219,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z275,Z3601,Z7119,Z275⟩,⟨Z1038,(R Z4859 u102 102),Z1038,Z1038⟩,⟨(R Z1946 u40 40),Z5728,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6472,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u42 Z472 42),Z3774,Z7330,(R u42 Z472 42)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5012 u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5887,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6663,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4092,Z7644,(R u79 Z658 79)⟩,⟨Z1495,(R Z5164 u102 102),Z1495,Z1495⟩,⟨Z2384,Z6080,Z2384,Z2384⟩,⟨(R u122 Z3222 122),Z6819,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),Z6853,(R u65 Z19 65)⟩,⟨Z703,Z4180,Z7694,Z703⟩,⟨(R u90 Z1539 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2503 u108 108),Z6120,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3452,Z7025,(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z1832 44),Z5432,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2678,Z6278,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z344 79),Z3651,Z7167,(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),Z4910,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2076 104),Z5774,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z544 79),Z3854,Z7423,(R u79 Z544 79)⟩,⟨Z1389,Z5045,Z1389,Z1389⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨(R u44 Z3091 44),Z6722,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),Z6899,(R u1 Z36 1)⟩,⟨Z720,(R (R Z4290 u22 22) u86 86),Z7738,Z720⟩,⟨(R Z1630 u24 24),(R (R Z5358 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7059,(R u1 Z195 1)⟩,⟨Z935,Z4738,Z935,Z935⟩,⟨Z1873,(R Z5624 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6326,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3688,Z7228,(R u88 Z393 88)⟩,⟨(R u88 Z1228 88),(R (R Z4947 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2130 u106 106),(R Z5807 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 Z2899 104),Z6564,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u44 Z585 44),Z3884,Z7483,(R u44 Z585 44)⟩,⟨Z1426,(R (R Z5083 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2343,Z6023,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6746,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,Z6943,(R u65 Z69 65)⟩,⟨(R u79 Z746 79),(R Z4480 u102 102),Z7785,(R u79 Z746 79)⟩,⟨(R u42 Z1723 42),(R (R Z5377 u22 22) u86 86),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2570 113),Z6191,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z247,Z3553,Z7103,Z247⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4793 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨Z2767,Z6438,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z440 65),Z3749,Z7251,(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),Z4991,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2191 44),Z5833,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2952 113),Z6608,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4052,Z7603,(R u15 Z619 15)⟩,⟨Z1452,Z5146,Z1452,Z1452⟩,⟨(R u42 Z2360 42),Z6061,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u122 Z3208 122),Z6785,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,Z6990,(R u65 Z126 65)⟩,⟨(R u15 Z765 15),Z4580,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R (R Z5395 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2623 113),Z6226,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3615,Z7125,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1046 u22 22),Z4864,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2001 u40 40),Z5741,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),Z6486,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3799,Z7341,(R u90 Z491 90)⟩,⟨Z1343,Z5017,Z1343,Z1343⟩,⟨(R u44 Z2248 44),Z5956,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3031 63),Z6668,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z671,Z4108,Z7650,Z671⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R Z2397 u106 106),Z6090,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),Z6825,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3261 127),Z6878,(R u65 Z23 65)⟩,⟨Z707,(R (R Z4262 u22 22) u86 86),Z7702,Z707⟩,⟨Z1553,(R (R Z5341 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z6126,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3458,Z7037,(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4688,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1841 u40 40),(R Z5479 u102 102),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2684,Z6286,Z2684,Z2684⟩⟩,⟨⟨Z354,Z3665,Z7177,Z354⟩,⟨(R u88 Z1161 88),Z4916,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5779,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2881 u24 24),Z6540,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3866,Z7432,(R u79 Z555 79)⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨Z2317,Z5999,Z2317,Z2317⟩,⟨(R u122 Z3108 122),Z6728,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3294 127),Z6909,(R u1 Z40 1)⟩,⟨(R u15 Z726 15),(R (R Z4298 u22 22) u86 86),Z7745,(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R (R Z5362 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3505,Z7069,(R u1 Z213 1)⟩,⟨(R u84 Z948 84),Z4747,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1892,Z5648,Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6342,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3719,Z7234,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1248,(R (R Z4951 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2135,(R Z5812 u102 102),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6578,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z599,Z3976,Z7576,Z599⟩,⟨Z1430,(R (R Z5087 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6755,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z6971,Z88⟩,⟨(R u79 Z750 79),(R Z4518 u102 102),Z7806,(R u79 Z750 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5381 u22 22) u86 86),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2574 113),Z6198,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z262,Z3561,Z7108,Z262⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1932,Z5715,Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z6453,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,Z7263,(R u65 Z449 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5002,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R u113 Z2958 113),Z6618,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4060 u22 22) u86 86),Z7627,(R u15 Z634 15)⟩,⟨Z1467,Z5151,Z1467,Z1467⟩,⟨Z2364,Z6066,Z2364,Z2364⟩,⟨Z3212,Z6808,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,Z6997,(R u65 Z130 65)⟩,⟨(R u79 Z785 79),(R Z4604 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1812,(R (R Z5406 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6246,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3619,Z7131,Z300⟩,⟨Z1065,(R Z4875 u102 102),Z1065,Z1065⟩,⟨(R u104 Z2007 104),Z5750,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),Z6496,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3811,Z7351,(R u90 Z502 90)⟩,⟨Z1357,(R Z5023 u102 102),Z1357,Z1357⟩,⟨(R u44 Z2252 44),Z5962,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3050 127),Z6694,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z682,(R (R Z4126 u22 22) u86 86),Z7663,Z682⟩,⟨Z1516,Z5186,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6095,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z6830,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),Z6837,(R u1 Z4 1)⟩,⟨Z691,Z4152,Z7676,Z691⟩,⟨(R u90 Z1527 90),(R (R Z5315 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z150,Z3399,Z7006,Z150⟩,⟨(R u79 Z790 79),(R Z4614 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1818,(R (R Z5411 u22 22) u86 86),Z1818,Z1818⟩,⟨Z2664,Z6256,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z320 15),Z3639,Z7142,(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),Z4890,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2062 104),(R Z5757 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2841 127),Z6512,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3826,Z7368,(R u15 Z518 15)⟩,⟨Z1366,Z5030,Z1366,Z1366⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5978,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u127 Z3062 127),Z6713,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),Z6889,(R u65 Z28 65)⟩,⟨Z713,(R (R Z4272 u22 22) u86 86),Z7719,Z713⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5349 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3465,Z7045,(R u84 Z183 84)⟩,⟨(R (R Z887 u20 20) u22 22),Z4712,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1854,Z5604,Z1854,Z1854⟩,⟨(R u84 Z2691 84),Z6308,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3675,Z7200,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4939 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u42 Z2086 42),(R Z5791 u102 102),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2886,Z6555,Z2886,Z2886⟩⟩,⟨⟨Z567,Z3877,Z7450,Z567⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5075 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2327,Z6014,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6736,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3299 127),Z6921,(R u1 Z45 1)⟩,⟨(R u15 Z735 15),(R (R Z4308 u22 22) u86 86),Z7763,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5369 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6164,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,Z7074,(R u65 Z227 65)⟩,⟨Z961,(R (R Z4784 u22 22) u86 86),Z961,Z961⟩,⟨Z1911,Z5666,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6411,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,Z7240,(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),Z4979,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2143 42),Z5823,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2929 49),Z6588,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z612,(R Z4016 u102 102),Z7591,Z612⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5125,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u42 Z2353 42),Z6040,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3192,Z6769,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z6979,(R u1 Z101 1)⟩,⟨(R u79 Z757 79),Z4546,Z7849,(R u79 Z757 79)⟩,⟨Z1786,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6211,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3591,Z7115,(R Z271 u22 22)⟩,⟨(R u84 Z1020 84),(R Z4850 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1943,(R Z5722 u102 102),Z1943,Z1943⟩,⟨(R Z2801 u86 86),Z6463,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z460,Z3767,Z7290,Z460⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5009,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R Z2240 u108 108),Z5875,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6659,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4084,Z7640,(R u79 Z648 79)⟩,⟨Z1482,(R Z5159 u102 102),Z1482,Z1482⟩,⟨Z2372,Z6072,Z2372,Z2372⟩,⟨Z3217,Z6815,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),Z6844,(R u1 Z9 1)⟩,⟨Z696,Z4168,Z7688,Z696⟩,⟨(R u90 Z1533 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2478 u40 40),Z6117,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨(R Z162 u20 20),Z3434,Z7013,(R Z162 u20 20)⟩,⟨Z810,Z4636,Z810,Z810⟩,⟨(R u44 Z1826 44),(R (R Z5415 u22 22) u86 86),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2671 u20 20),Z6270,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3645,Z7159,(R u79 Z340 79)⟩,⟨Z1142,(R (R Z4905 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u104 Z2073 104),Z5762,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2850 127),Z6526,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,Z7395,(R u15 Z531 15)⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨(R u44 Z2261 44),Z5989,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3079 44),Z6719,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),Z6893,(R u65 Z32 65)⟩,⟨Z717,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7728,Z717⟩,⟨Z1606,(R (R Z5353 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3491,Z7056,(R u84 Z187 84)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4732,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u104 Z1863 104),(R Z5617 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2700,Z6314,Z2700,Z2700⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3682,Z7221,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2109,(R Z5803 u102 102),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6560,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u44 Z580 44),Z3881,Z7464,(R u44 Z580 44)⟩,⟨(R u90 Z1423 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2338,Z6019,Z2338,Z2338⟩,⟨(R u63 Z3140 63),Z6742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6935,(R u65 Z66 65)⟩,⟨(R u79 Z743 79),(R Z4436 u102 102),Z7774,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6182,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3539,Z7098,(R u65 Z238 65)⟩,⟨(R u84 Z1000 84),(R (R Z4789 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1919 u102 102),Z5681,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6419,Z2750,Z2750⟩⟩,⟨⟨Z429,Z3742,Z7246,Z429⟩,⟨(R u90 Z1268 90),Z4983,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5828,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6594,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z616 u108 108),Z4032,Z7597,(R Z616 u108 108)⟩,⟨Z1439,(R Z5139 u102 102),Z1439,Z1439⟩,⟨Z2357,Z6052,Z2357,Z2357⟩,⟨Z3201,Z6781,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z6984,(R u65 Z116 65)⟩,⟨(R u15 Z762 15),Z4572,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,(R (R Z5392 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6220,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z284,Z3602,Z7120,Z284⟩,⟨Z1043,Z4860,Z1043,Z1043⟩,⟨(R Z1948 u40 40),Z5730,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6478,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z480 u26 26),Z3793,Z7332,(R Z480 u26 26)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5013,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5915,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),Z4098,Z7646,(R u79 Z659 79)⟩,⟨Z1496,Z5166,Z1496,Z1496⟩,⟨Z2390,Z6086,Z2390,Z2390⟩,⟨Z3223,Z6820,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3258 127),Z6854,(R u65 Z20 65)⟩,⟨Z704,Z4184,Z7695,Z704⟩,⟨Z1542,(R (R Z5325 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z6121,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3454,Z7031,(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4679,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z1833 44),Z5441,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2681,Z6279,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z346 79),Z3654,Z7168,(R u79 Z346 79)⟩,⟨(R u88 Z1156 88),(R Z4912 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5775,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2860,Z6536,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z545 79),Z3860,Z7424,(R u79 Z545 79)⟩,⟨Z1390,Z5046,Z1390,Z1390⟩,⟨Z2300,Z5994,Z2300,Z2300⟩,⟨(R Z3093 u58 58),Z6723,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),Z6905,(R u1 Z37 1)⟩,⟨Z721,(R (R Z4292 u22 22) u86 86),Z7739,Z721⟩,⟨(R Z1631 u24 24),(R (R Z5359 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6154,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7060,(R u1 Z200 1)⟩,⟨(R Z938 u20 20),Z4740,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1874,Z5628,Z1874,Z1874⟩,⟨(R u49 Z2718 49),Z6336,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3699,Z7229,(R u104 Z394 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4948 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5809 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6570,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z586,Z3885,Z7486,Z586⟩,⟨Z1427,(R (R Z5084 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2344,Z6024,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6752,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,Z6960,(R u65 Z70 65)⟩,⟨(R u79 Z747 79),Z4498,Z7791,(R u79 Z747 79)⟩,⟨(R u42 Z1726 42),(R (R Z5378 u22 22) u86 86),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2571 113),Z6194,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z249,Z3557,Z7104,Z249⟩,⟨(R u84 Z1006 84),(R (R Z4794 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,Z5704,Z1929,Z1929⟩,⟨(R Z2775 u22 22),Z6442,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7254,(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z4992,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u44 Z2197 44),Z5853,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2953 113),Z6614,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4057 u22 22) u86 86),Z7606,(R u15 Z621 15)⟩,⟨Z1453,Z5147,Z1453,Z1453⟩,⟨(R u42 Z2361 42),Z6062,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u122 Z3209 122),Z6790,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z6992,(R u65 Z127 65)⟩,⟨(R u15 Z766 15),Z4584,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R (R Z5396 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2624 113),Z6228,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3616,Z7126,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1048 u22 22),Z4866,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2002 u40 40),Z5747,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6488,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z496,Z3800,Z7343,Z496⟩,⟨Z1349,Z5019,Z1349,Z1349⟩,⟨(R u44 Z2249 44),Z5958,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3037 63),Z6690,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,Z4112,Z7654,Z677⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨(R (R Z2399 u102 102) u106 106),Z6091,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z6826,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3263 127),Z6879,(R u65 Z24 65)⟩,⟨Z708,(R (R Z4263 u22 22) u86 86),Z7703,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5342 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6130,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z176,Z3460,Z7040,Z176⟩,⟨(R u113 (R u65 Z857 65) 113),Z4696,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),Z5504,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2687,Z6288,Z2687,Z2687⟩⟩,⟨⟨Z364,Z3666,Z7190,Z364⟩,⟨(R u88 Z1162 88),Z4917,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2081 104),Z5781,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6546,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3868,Z7434,(R u79 Z556 79)⟩,⟨Z1400,Z5052,Z1400,Z1400⟩,⟨Z2318,Z6000,Z2318,Z2318⟩,⟨(R u122 Z3110 122),Z6729,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3295 127),Z6911,(R u1 Z41 1)⟩,⟨(R u15 Z728 15),(R (R Z4299 u22 22) u86 86),Z7746,(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),(R (R Z5363 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2538 113),Z6159,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z218,Z3506,Z7070,Z218⟩,⟨(R u84 Z949 84),Z4749,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1893,Z5650,Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6343,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z406,Z3729,Z7235,Z406⟩,⟨(R Z1256 u26 26),Z4953,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5813 u102 102),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6579,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z602,Z3978,Z7582,Z602⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5098,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u42 Z2349 42),Z6034,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3165 127),Z6756,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,Z6972,(R u1 Z89 1)⟩,⟨(R u79 Z751 79),(R Z4520 u102 102),Z7812,(R u79 Z751 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6199,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z265,Z3572,Z7109,Z265⟩,⟨(R u84 Z1010 84),(R (R Z4798 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1933,(R Z5717 u102 102),Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z6454,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7269,(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5003 u102 102),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u122 Z2992 122),Z6620,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z643,Z4072,Z7630,Z643⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨(R u42 Z2365 42),Z6067,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3213,Z6809,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z139,Z3393,Z6998,Z139⟩,⟨(R u79 Z786 79),(R Z4605 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,(R (R Z5407 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u113 Z2635 113),Z6250,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3620,Z7133,(R u15 Z305 15)⟩,⟨Z1069,Z4877,Z1069,Z1069⟩,⟨(R u104 Z2009 104),Z5752,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),Z6498,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z507 u106 106),Z3813,Z7353,(R Z507 u106 106)⟩,⟨Z1361,(R Z5024 u102 102),Z1361,Z1361⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5963,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u127 Z3051 127),Z6695,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z683,(R (R Z4127 u22 22) u86 86),Z7664,Z683⟩,⟨(R (R Z1521 u22 22) u26 26),Z5188,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6096,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z6831,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),Z6839,(R u1 Z5 1)⟩,⟨Z693,(R Z4154 u102 102),Z7682,Z693⟩,⟨Z1529,(R (R Z5316 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6108,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z152,Z3403,Z7007,Z152⟩,⟨(R u79 Z791 79),(R Z4616 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z1820 44),(R (R Z5412 u22 22) u86 86),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,Z6258,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z328 79),Z3641,Z7146,(R u79 Z328 79)⟩,⟨Z1075,Z4892,Z1075,Z1075⟩,⟨(R u104 Z2063 104),(R Z5758 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2846 127),Z6519,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3827,Z7374,(R u15 Z519 15)⟩,⟨Z1367,Z5032,Z1367,Z1367⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5982,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u127 Z3063 127),Z6714,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3268 63),Z6890,(R u65 Z29 65)⟩,⟨Z714,(R (R Z4274 u22 22) u86 86),Z7720,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5350 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3467,Z7047,(R u84 Z184 84)⟩,⟨(R (R Z888 u20 20) u26 26),Z4716,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z1856 104),Z5605,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2692 84),Z6310,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3677,Z7216,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4940 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u42 Z2090 42),(R Z5792 u102 102),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u104 Z2888 104),Z6556,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u44 Z574 44),Z3878,Z7451,(R u44 Z574 44)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5076 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2328,Z6015,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3300 127),Z6922,(R u65 Z62 65)⟩,⟨(R u15 Z739 15),(R (R Z4310 u22 22) u86 86),Z7764,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5370 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6170,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3525,Z7079,(R u65 Z232 65)⟩,⟨Z969,(R (R Z4786 u22 22) u86 86),Z969,Z969⟩,⟨Z1912,(R Z5672 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3738,Z7242,(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),Z4980,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2145 42),Z5824,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2930 49),Z6590,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z613 u108 108),Z4018,Z7593,(R Z613 u108 108)⟩,⟨(R u90 Z1436 90),Z5134,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u42 Z2354 42),Z6042,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3197,Z6770,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z6980,(R u1 Z102 1)⟩,⟨(R u15 Z759 15),(R Z4554 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1787,Z1787⟩,⟨(R u49 Z2596 49),Z6212,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3594,Z7116,(R Z272 u22 22)⟩,⟨Z1023,Z4855,Z1023,Z1023⟩,⟨Z1944,(R Z5723 u102 102),Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),Z6470,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u42 Z463 42),Z3769,Z7299,(R u42 Z463 42)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5010,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6660,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4086 u102 102),Z7641,(R u79 Z656 79)⟩,⟨Z1490,(R Z5160 u102 102),Z1490,Z1490⟩,⟨Z2377,Z6078,Z2377,Z2377⟩,⟨(R u122 Z3220 122),Z6816,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3255 127),Z6845,(R u1 Z12 1)⟩,⟨Z697,Z4172,Z7689,Z697⟩,⟨Z1536,(R (R Z5321 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u104 Z2494 104),Z6118,(R u104 Z2494 104),(R u104 Z2494 104)⟩⟩,⟨⟨Z163,Z3446,Z7014,Z163⟩,⟨(R u49 (R u1 Z821 1) 49),Z4640,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z1827 44),(R (R Z5416 u22 22) u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2672 u20 20),Z6271,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3647,Z7160,(R u79 Z341 79)⟩,⟨(R Z1150 u24 24),Z4908,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2074 104),Z5763,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2852 127),Z6527,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3831,Z7413,(R u79 Z539 79)⟩,⟨Z1387,Z5043,Z1387,Z1387⟩,⟨(R u44 Z2262 44),Z5990,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3080,Z6720,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),Z6897,(R u65 Z34 65)⟩,⟨Z718,(R (R (R Z4279 u22 22) u86 86) u102 102),Z7730,Z718⟩,⟨(R Z1627 u24 24),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6146,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z189,Z3493,Z7057,Z189⟩,⟨Z917,Z4733,Z917,Z917⟩,⟨(R Z1868 u108 108),(R Z5621 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2705 49),Z6318,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3684,Z7223,(R u88 Z391 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2121,(R Z5805 u102 102),Z2121,Z2121⟩,⟨(R u104 Z2897 104),Z6562,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u44 Z581 44),Z3882,Z7465,(R u44 Z581 44)⟩,⟨(R u90 Z1424 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,Z6020,Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z6936,(R u65 Z67 65)⟩,⟨(R u79 Z744 79),Z4464,Z7783,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5374 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6186,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3540,Z7099,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1920 u102 102),Z5683,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6426,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3746,Z7248,(R u65 Z434 65)⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R u42 Z2154 42),Z5829,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6596,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z617 u108 108),Z4044,Z7599,(R Z617 u108 108)⟩,⟨(R u84 Z1440 84),Z5140,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2358,Z6054,Z2358,Z2358⟩,⟨(R Z3202 u58 58),Z6783,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3370,Z6986,(R u65 Z117 65)⟩,⟨(R u15 Z763 15),Z4574,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,(R (R Z5393 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2621 113),Z6222,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3613,Z7122,(R Z294 u86 86)⟩,⟨(R Z1044 u22 22),Z4862,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2806,Z6479,Z2806,Z2806⟩⟩,⟨⟨Z486,Z3794,Z7333,Z486⟩,⟨(R u90 Z1335 90),Z5015,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5954,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3024 63),Z6666,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4100,Z7648,(R u79 Z660 79)⟩,⟨Z1497,Z5167,Z1497,Z1497⟩,⟨(R (R Z2395 u102 102) u106 106),Z6087,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3227,Z6821,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3259 127),Z6860,(R u65 Z21 65)⟩,⟨Z705,Z4188,Z7697,Z705⟩,⟨(R u90 Z1545 90),(R (R Z5326 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),Z6123,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3455,Z7032,(R Z167 u20 20)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4680,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1834,Z5462,Z1834,Z1834⟩,⟨(R u84 Z2682 84),Z6280,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z349,Z3661,Z7170,Z349⟩,⟨(R u88 Z1158 88),Z4913,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5777,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2870,Z6538,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z3861,Z7426,(R u79 Z550 79)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨Z2303,Z5995,Z2303,Z2303⟩,⟨(R u122 Z3099 122),Z6725,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3292 127),Z6906,(R u1 Z38 1)⟩,⟨Z722,(R (R Z4294 u22 22) u86 86),Z7742,Z722⟩,⟨(R u88 Z1643 88),(R (R Z5360 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2535 113),Z6155,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3501,Z7065,(R u1 Z201 1)⟩,⟨(R Z940 u20 20),(R Z4742 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1875,Z5630,Z1875,Z1875⟩,⟨(R u49 Z2719 49),Z6338,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3701,Z7230,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,(R (R Z4949 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R Z5810 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2902 104),Z6571,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z593,Z3886,Z7567,Z593⟩,⟨(R u84 Z1428 84),(R (R Z5085 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6753,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z6961,(R u65 Z71 65)⟩,⟨(R u79 Z748 79),Z4506,Z7792,(R u79 Z748 79)⟩,⟨Z1735,(R (R Z5379 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6195,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨Z251,Z3559,Z7105,Z251⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4795 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1930,Z5707,Z1930,Z1930⟩,⟨(R Z2776 u22 22),Z6444,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z7255,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),Z4996,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2215,Z5857,Z2215,Z2215⟩,⟨(R u113 Z2955 113),Z6615,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4058 u22 22) u86 86),Z7609,(R u15 Z622 15)⟩,⟨Z1464,(R Z5148 u102 102),Z1464,Z1464⟩,⟨Z2362,Z6063,Z2362,Z2362⟩,⟨(R u122 Z3210 122),Z6791,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,Z6993,(R u65 Z128 65)⟩,⟨(R u15 Z767 15),Z4588,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R Z5404 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6234,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3617,Z7128,(R (R Z298 u86 86) u102 102)⟩,⟨Z1063,(R Z4872 u102 102),Z1063,Z1063⟩,⟨(R u104 Z2004 104),Z5748,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3809,Z7344,(R u90 Z497 90)⟩,⟨Z1355,Z5020,Z1355,Z1355⟩,⟨(R u44 Z2250 44),Z5959,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3045 127),Z6691,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z679,Z4116,Z7657,Z679⟩,⟨Z1504,Z5181,Z1504,Z1504⟩,⟨(R (R Z2400 u102 102) u106 106),Z6092,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z6827,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,Z6881,(R u65 Z25 65)⟩,⟨Z709,(R (R Z4266 u22 22) u86 86),Z7706,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3462,Z7041,(R u84 Z177 84)⟩,⟨Z864,Z4700,Z864,Z864⟩,⟨Z1848,Z5598,Z1848,Z1848⟩,⟨(R u84 Z2688 84),Z6298,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z375 u40 40),Z3668,Z7191,(R Z375 u40 40)⟩,⟨Z1167,Z4919,Z1167,Z1167⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5784,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6547,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),Z3873,Z7441,(R u79 Z557 79)⟩,⟨Z1401,Z5053,Z1401,Z1401⟩,⟨Z2319,Z6006,Z2319,Z2319⟩,⟨(R u122 Z3112 122),Z6731,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3296 127),Z6914,(R u1 Z42 1)⟩,⟨(R u15 Z730 15),(R (R Z4300 u22 22) u86 86),Z7755,(R u15 Z730 15)⟩,⟨Z1655,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2540 113),Z6160,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,Z7071,(R u65 Z221 65)⟩,⟨(R u84 Z950 84),(R (R Z4752 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6344,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3730,Z7236,(R u1 Z408 1)⟩,⟨(R Z1257 u26 26),Z4955,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5814 u102 102),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨Z603,Z3980,Z7585,Z603⟩,⟨(R u90 Z1432 90),Z5101,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2350,Z6035,Z2350,Z2350⟩,⟨(R u127 Z3166 127),Z6761,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,Z6974,(R u1 Z90 1)⟩,⟨(R u79 Z752 79),Z4522,Z7813,(R u79 Z752 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6202,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R Z268 u22 22),Z3575,Z7110,(R Z268 u22 22)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4827,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1934,(R Z5719 u102 102),Z1934,Z1934⟩,⟨Z2781,Z6455,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7270,(R u65 Z452 65)⟩,⟨(R u90 Z1326 90),Z5004,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2236 u108 108),Z5863,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6622,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4074,Z7633,(R u79 Z645 79)⟩,⟨Z1471,Z5153,Z1471,Z1471⟩,⟨(R u42 Z2366 42),Z6068,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u122 Z3214 122),Z6810,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨Z141,Z3394,Z6999,Z141⟩,⟨(R u79 Z787 79),(R Z4606 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1814,(R (R Z5408 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z6253,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3632,Z7134,(R u15 Z308 15)⟩,⟨(R Z1070 u86 86),Z4878,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2010 104),(R Z5753 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2834 127),Z6499,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z512,Z3816,Z7359,Z512⟩,⟨Z1362,(R Z5025 u102 102),Z1362,Z1362⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5964,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3056 127),Z6696,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R (R Z4128 u22 22) u86 86),Z7665,Z688⟩,⟨(R (R Z1522 u22 22) u26 26),Z5189,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6102,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z6833,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3252 127),Z6840,(R u1 Z6 1)⟩,⟨Z694,(R Z4156 u102 102),Z7683,Z694⟩,⟨Z1530,(R (R Z5317 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z154,Z3417,Z7010,Z154⟩,⟨(R u79 Z793 79),(R Z4620 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,(R (R Z5413 u22 22) u86 86),Z1821,Z1821⟩,⟨(R Z2669 u20 20),Z6262,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3642,Z7149,(R u79 Z331 79)⟩,⟨Z1129,Z4894,Z1129,Z1129⟩,⟨(R u104 Z2064 104),(R Z5759 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2847 127),Z6522,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3828,Z7385,(R u15 Z524 15)⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨(R u44 Z2259 44),Z5986,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3068,Z6715,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3269 63),Z6891,(R u65 Z30 65)⟩,⟨Z715,(R (R Z4276 u22 22) u86 86),Z7721,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5351 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6138,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z185,Z3488,Z7050,Z185⟩,⟨(R (R Z889 u22 22) u26 26),Z4720,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z1857 104),Z5611,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u84 Z2693 84),Z6311,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3679,Z7217,(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4941 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2095,(R Z5795 u102 102),Z2095,Z2095⟩,⟨(R u104 Z2891 104),Z6558,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z577,Z3879,Z7453,Z577⟩,⟨(R u90 Z1421 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨(R u63 Z3137 63),Z6738,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3316,Z6923,(R u65 Z63 65)⟩,⟨(R u15 Z741 15),(R Z4336 u102 102),Z7766,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5371 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6174,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,Z7095,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4787 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1913,(R Z5674 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3739,Z7244,(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),Z4981,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5826,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u49 Z2932 49),Z6591,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z614 u108 108),Z4020,Z7594,(R Z614 u108 108)⟩,⟨(R u84 Z1437 84),Z5136,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u42 Z2355 42),Z6043,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3198 u58 58),Z6771,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,Z6982,(R u1 Z104 1)⟩,⟨(R u15 Z760 15),Z4560,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1788,Z1788⟩,⟨(R u49 Z2597 49),Z6218,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3595,Z7118,(R Z273 u22 22)⟩,⟨Z1037,Z4857,Z1037,Z1037⟩,⟨(R Z1945 u40 40),(R Z5724 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6471,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u42 Z466 42),Z3773,Z7322,(R u42 Z466 42)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5011,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5883,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6662,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4088 u102 102),Z7643,(R u79 Z657 79)⟩,⟨Z1494,(R Z5161 u102 102),Z1494,Z1494⟩,⟨Z2378,Z6079,Z2378,Z2378⟩,⟨(R u122 Z3221 122),Z6818,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3256 127),Z6846,(R u1 Z18 1)⟩,⟨Z702,Z4176,Z7691,Z702⟩,⟨(R u90 Z1538 90),(R (R Z5323 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u104 Z2495 104),Z6119,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z164 u20 20),Z3451,Z7024,(R Z164 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4644,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,(R (R Z5417 u22 22) u86 86),Z1828,Z1828⟩,⟨(R Z2673 u20 20),Z6272,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3649,Z7161,(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z4909,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2075 104),Z5764,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z543 79),Z3832,Z7415,(R u79 Z543 79)⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨(R u44 Z2267 44),Z5991,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3089,Z6721,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),Z6898,Z35⟩,⟨Z719,(R (R Z4282 u22 22) u86 86),Z7733,Z719⟩,⟨Z1629,(R (R Z5355 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z194,Z3495,Z7058,Z194⟩,⟨Z934,(R (R Z4735 u22 22) u86 86),Z934,Z934⟩,⟨Z1871,(R Z5623 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6319,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3686,Z7227,(R u104 Z392 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4946 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2122,(R Z5806 u102 102),Z2122,Z2122⟩,⟨(R u88 Z2898 88),Z6563,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z582,Z3883,Z7466,Z582⟩,⟨(R u84 Z1425 84),(R (R Z5082 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,Z6022,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,Z6938,(R u65 Z68 65)⟩,⟨(R u79 Z745 79),Z4470,Z7784,(R u79 Z745 79)⟩,⟨Z1712,(R (R Z5376 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6190,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨Z244,Z3542,Z7101,Z244⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4791 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1922 u102 102),Z5700,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,Z6436,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z437 65),Z3747,Z7249,(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),Z4988,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6607,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z618,Z4046,Z7601,Z618⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨(R u42 Z2359 42),Z6058,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3203 u58 58),Z6784,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z6989,(R u65 Z118 65)⟩,⟨(R u15 Z764 15),Z4576,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,(R (R Z5394 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2622 113),Z6224,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3614,Z7124,(R Z295 u102 102)⟩,⟨(R Z1045 u22 22),Z4863,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1999 u40 40),Z5739,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2808 63),Z6482,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3795,Z7337,(R u90 Z488 90)⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨(R u44 Z2247 44),Z5955,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3025 63),Z6667,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4104,Z7649,Z669⟩,⟨Z1499,Z5168,Z1499,Z1499⟩,⟨(R (R Z2396 u102 102) u106 106),Z6088,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3260 127),Z6861,(R u65 Z22 65)⟩,⟨Z706,(R (R Z4254 u22 22) u86 86),Z7701,Z706⟩,⟨(R Z1550 u86 86),(R (R Z5340 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),Z6124,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z172,Z3456,Z7034,Z172⟩,⟨(R u113 (R u65 Z853 65) 113),Z4684,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1838 44),Z5465,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2683 84),Z6282,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z353,Z3663,Z7176,Z353⟩,⟨(R u88 Z1159 88),Z4915,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5778,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2880 u40 40),Z6539,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3864,Z7431,(R u79 Z551 79)⟩,⟨Z1393,Z5050,Z1393,Z1393⟩,⟨Z2316,Z5998,Z2316,Z2316⟩,⟨(R u122 Z3101 122),Z6727,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3293 127),Z6907,(R u1 Z39 1)⟩,⟨Z723,(R (R Z4297 u22 22) u86 86),Z7744,Z723⟩,⟨(R u88 Z1646 88),(R (R Z5361 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2536 113),Z6156,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3503,Z7066,(R u1 Z211 1)⟩,⟨(R Z941 u20 20),Z4745,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1887,Z5639,Z1887,Z1887⟩,⟨Z2724,Z6340,Z2724,Z2724⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3706,Z7232,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1247,(R (R Z4950 u22 22) u86 86),Z1247,Z1247⟩,⟨(R Z2134 u106 106),(R Z5811 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2903 88),Z6572,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z594,(R (R Z3911 u22 22) u86 86),Z7568,Z594⟩,⟨(R u84 Z1429 84),(R (R Z5086 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6754,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z87,Z3326,Z6968,Z87⟩,⟨(R u79 Z749 79),Z4512,Z7794,(R u79 Z749 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5380 u22 22) u86 86),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2573 113),Z6196,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z260,Z3560,Z7107,Z260⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1931,(R Z5708 u102 102),Z1931,Z1931⟩,⟨(R Z2777 u22 22),Z6451,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7262,(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5001,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4059 u22 22) u86 86),Z7620,(R u15 Z630 15)⟩,⟨Z1465,Z5149,Z1465,Z1465⟩,⟨Z2363,Z6064,Z2363,Z2363⟩,⟨Z3211,Z6807,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3380,Z6995,(R u65 Z129 65)⟩,⟨(R u15 Z768 15),(R Z4592 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R (R Z5405 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6242,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3618,Z7129,(R (R Z299 u86 86) u102 102)⟩,⟨Z1064,(R Z4874 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2006 104),Z5749,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2820 63),Z6495,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z499 90),Z3810,Z7349,(R u90 Z499 90)⟩,⟨Z1356,(R Z5021 u102 102),Z1356,Z1356⟩,⟨(R u44 Z2251 44),Z5960,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3049 127),Z6692,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z680,Z4120,Z7658,Z680⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z6829,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3265 63),Z6884,(R u65 Z26 65)⟩,⟨Z710,(R (R Z4267 u22 22) u86 86),Z7709,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5344 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3463,Z7042,(R u84 Z181 84)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4704,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z1850 104),(R Z5599 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u84 Z2689 84),Z6302,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3670,Z7194,(R (R Z376 u24 24) u40 40)⟩,⟨Z1174,Z4920,Z1174,Z1174⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),Z6548,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z562,Z3874,Z7444,Z562⟩,⟨Z1404,Z5054,Z1404,Z1404⟩,⟨Z2321,Z6007,Z2321,Z2321⟩,⟨(R Z3122 u108 108),Z6733,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3297 127),Z6915,(R u1 Z43 1)⟩,⟨(R u15 Z732 15),(R (R Z4302 u22 22) u86 86),Z7756,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5365 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6162,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z225 65),Z3521,Z7072,(R u65 Z225 65)⟩,⟨(R u84 Z951 84),Z4757,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1896,Z5659,Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6409,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3732,Z7238,(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),Z4962,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5815 u102 102),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u49 Z2926 49),Z6586,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z605,(R (R Z3986 u22 22) u86 86),Z7588,Z605⟩,⟨(R u90 Z1433 90),Z5116,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨Z3177,Z6762,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,Z6976,(R u1 Z91 1)⟩,⟨(R u79 Z753 79),Z4534,Z7815,(R u79 Z753 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5385 u22 22) u86 86) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2577 113),Z6203,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z269,Z3582,Z7112,Z269⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4829 u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1941,(R Z5720 u102 102),Z1941,Z1941⟩,⟨Z2790,Z6456,Z2790,Z2790⟩⟩,⟨⟨Z455,Z3764,Z7287,Z455⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5006,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R Z2237 u108 108),Z5864,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6623,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4076,Z7637,(R u79 Z646 79)⟩,⟨Z1478,Z5156,Z1478,Z1478⟩,⟨(R u42 Z2367 42),Z6070,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u122 Z3215 122),Z6812,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨Z146,Z3395,Z7001,Z146⟩,⟨(R u79 Z788 79),(R Z4608 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,(R (R Z5409 u22 22) u86 86),Z1815,Z1815⟩,⟨Z2645,Z6254,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z309 15),Z3633,Z7135,(R u15 Z309 15)⟩,⟨(R Z1071 u86 86),Z4879,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,(R Z5755 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z6502,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3817,Z7360,(R u15 Z513 15)⟩,⟨Z1363,(R Z5027 u102 102),Z1363,Z1363⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5966,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3057 127),Z6702,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4144,Z7674,Z689⟩,⟨(R (R Z1525 u22 22) u26 26),Z5192,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6103,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39629 ok39629)
