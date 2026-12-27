import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s12726 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 8707836095766389784658) (lf 1335443) (lf 1335443)) (lf 1777753) (lf 3342661) (lf 102260219002924)) (node (lf 32438747504683) (lf 8929278100447367282850) (lf 92369915854888) (lf 118753161674760)) (node (lf 1515577) (lf 16443662515) (lf 981891933633462330) (lf 990885382684229668)) (node (lf 140750441906360) (lf 1007727) (lf 1080969471201902620) (lf 6936804531906789441586))) (node (node (lf 14161191059) (lf 1126020867820241098) (lf 3408225) (lf 136347495596076)) (node (lf 4362461225) (lf 1892519) (lf 102265520603180) (lf 134148203872264)) (node (lf 16711622825) (lf 138555110105316) (lf 13086916686) (lf 1062952873400696868)) (node (lf 1630405) (lf 8658034753) (lf 963862685005758504) (lf 8117450201319434911804))) (node (node (lf 10478164998020239958042) (lf 15101305051) (lf 3187075) (lf 981890277923356718)) (node (lf 4094107699) (lf 16040960235) (lf 100066497314862) (lf 9002776801278559600660)) (node (lf 35738222026781) (lf 13872496543863466033208) (lf 1135024766928781398) (lf 1098997064119549988)) (node (lf 62128917192783) (lf 3326217) (lf 8265006128515753967656) (lf 945863679390908484))) (node (node (lf 88255274378863047984037892) (lf 17181712600) (lf 13086588956) (lf 1080969471202066496)) (node (lf 7852236821) (lf 1957999) (lf 136352529055790) (lf 801731996492808228)) (node (lf 139101174472891) (lf 16846315707) (lf 1080956277062172700) (lf 6789203553321033809962)) (node (lf 46734814781461) (lf 3359031) (lf 100059182383148) (lf 8117540278809540624454)))) (node (node (node (node (lf 2483101701) (lf 9003002018643323879512) (lf 2483101701) (lf 2483101701)) (lf 66526963769429) (lf 3162443) (lf 1135009369000722476)) (node (lf 3020251173) (lf 7852564549) (lf 981877088682983464) (lf 91264834125832)) (node (lf 35737953558569) (lf 9224480056519836713138) (lf 1135014320964337722) (lf 846774590507466788)) (node (lf 581699) (lf 2105591) (lf 837761893560320040) (lf 9002857882564526833714))) (node (node (lf 1220754) (lf 137453652033738) (lf 3514795) (lf 1135026961187029036)) (node (lf 7583670313) (lf 1974503) (lf 13086916652) (lf 801722100888141844)) (node (lf 94902964506261946789871642) (lf 7986667575) (lf 136352529055822) (lf 972885277557686308)) (node (lf 12175328513094792527882) (lf 17249050849) (lf 1116985074618056744) (lf 8707773033276978577468))) (node (node (lf 270359) (lf 794719) (lf 3416479) (lf 1135012667535654958)) (node (lf 4094058517) (lf 15772246187) (lf 107215269134382) (lf 9002857866071852417044)) (node (lf 8389107771) (lf 16712130745) (lf 1135026965952036954) (lf 6936777503711955402790)) (node (lf 133605361377491) (lf 3490077) (lf 92364614516776) (lf 8707809066472044118084))) (node (node (lf 126455112851618) (lf 1990885) (lf 107214866432028) (lf 131948912214094)) (node (lf 11363716799950966112276) (lf 16175194347) (lf 107214598160438) (lf 91264834125860)) (node (lf 16912982202) (lf 114852675792889672658288700) (lf 102258474057756) (lf 7305757423382114566186)) (node (lf 64327403610181) (lf 3522871) (lf 123151745138732) (lf 7969939306820854759498)))) (node (node (node (lf 4764803079) (lf 16711885015) (lf 3408215) (lf 1080969471201902636)) (node (lf 4094009381) (lf 2007269) (lf 1080956280485314600) (lf 882803388063301640)) (node (lf 8120639529) (lf 66528306045013) (lf 981891934036115520) (lf 101160438923300)) (node (lf 1663171) (lf 2023663) (lf 963862685005742120) (lf 1098976173398556722))) (node (node (lf 1507476) (lf 53332555816989) (lf 3482023) (lf 1135043453861691436)) (node (lf 3959873587) (lf 1876137) (lf 119859854393388) (lf 945837291111481364)) (node (lf 103366643826858) (lf 16577880247) (lf 123158389325908) (lf 1062960569982205988)) (node (lf 1810635) (lf 17249018049) (lf 8855256902879259574312) (lf 9002956967253887303740))) (node (node (lf 6509830173) (lf 1843297) (lf 3359103) (lf 1008923970718318638)) (node (lf 7852154901) (lf 13429734148749317144620) (lf 117658683621422) (lf 8117450179329202356244)) (node (lf 4362575901) (lf 17249018041) (lf 1117024662070427760) (lf 9002857875967457067046)) (node (lf 1089988771729391762) (lf 3195173) (lf 1080956277062533160) (lf 9002983993249698086980))) (node (node (lf 2751782949) (lf 1990887) (lf 13086916636) (lf 945837291111350280)) (node (lf 93696104730989123407855638) (lf 7584194641) (lf 1080963977066709046) (lf 828755793682972708)) (node (lf 516151) (lf 141304224719037) (lf 123151745122332) (lf 8707709972986590625834)) (node (lf 64327135043605) (lf 3350935) (lf 837769590141796396) (lf 9002983996548232970314)))) (node (node (node (lf 1188972292462395396) (lf 51133398278219) (lf 3391835) (lf 117653516222508)) (node (lf 7449468971) (lf 6912794663) (lf 10939121708) (lf 1062952873400696840)) (node (lf 12416639145) (lf 1135043461982863588) (lf 1080971125838446656) (lf 891816085010481188)) (node (lf 1459221259480481796) (lf 8658067553) (lf 1134999473395957800) (lf 882806687403638840))) (node (node (lf 6107144219) (lf 68725987057749) (lf 3424633) (lf 1080963973643681838)) (node (lf 133603213598867) (lf 2039977) (lf 131954482479148) (lf 747678907372978196)) (node (lf 137451504287914) (lf 9150697582724241866934) (lf 981902379597906006) (lf 972892974139195428)) (node (lf 1941725) (lf 3187075) (lf 9150422822457658785832) (lf 9002902928456405270596))) (node (node (lf 1368227) (lf 106390194929471084095471648) (lf 3539327) (lf 8043645209526441345082)) (node (lf 7852204069) (lf 139104396091621) (lf 123158389325870) (lf 8117513229723985657876)) (node (lf 68723839311901) (lf 16980599027) (lf 819747494782369820) (lf 1098969576328790054)) (node (lf 51132995625029) (lf 3162407) (lf 8855446054063609479208) (lf 1098987168514834502))) (node (node (lf 2751766537) (lf 1925315) (lf 131952334995484) (lf 101158828146696)) (node (lf 1107986675685277862) (lf 140753663541484) (lf 107214866595898) (lf 909820588183601188)) (node (lf 96718788228421268288241696) (lf 9445872513899808129212) (lf 100059182383132) (lf 1062942977796210730)) (node (lf 118761685926086) (lf 3522881) (lf 1080963973643681836) (lf 990910671452045392))))) (node (node (node (node (node (lf 1597587) (lf 9002984000946279481426) (lf 1597587) (lf 1597587)) (lf 53332287348821) (lf 3162439) (lf 981886979388424236)) (node (lf 12483649698) (lf 7852630117) (lf 864783498371137576) (lf 129749620129800)) (node (lf 4362543159) (lf 16577880243) (lf 1008913531397734458) (lf 1062942977795899428)) (node (lf 17181450428) (lf 1007679) (lf 1080983764853276700) (lf 8707691962986127622194))) (node (node (lf 14161436819) (lf 120960977617098) (lf 3440993) (lf 138546787287084)) (node (lf 7583686697) (lf 16040911015) (lf 105564055535660) (lf 1098993765584617480)) (node (lf 1116998273120780456) (lf 2023543) (lf 117660831105102) (lf 1098981670956531748)) (node (lf 1777863) (lf 8657969249) (lf 981877083783675944) (lf 8707746011679214305340))) (node (node (lf 10478164998020038606868) (lf 16980353243) (lf 3219847) (lf 1008911876090232878)) (node (lf 3825623077) (lf 15906726059) (lf 102265520603182) (lf 6936777493816350752788)) (node (lf 68723839311931) (lf 13872528070710259286072) (lf 1008926176385433690) (lf 1099008059235991588)) (node (lf 184725470322766) (lf 3375389) (lf 8855301938875533361192) (lf 1098986069003206724))) (node (node (lf 30239724216359) (lf 843877) (lf 10939121692) (lf 8855419045659984740416)) (node (lf 7852040213) (lf 7584211023) (lf 138549404860462) (lf 828753594659684388)) (node (lf 12886450362) (lf 16846119099) (lf 1116985074618007580) (lf 6936777505910978658346)) (node (lf 64327135158293) (lf 3408183) (lf 105557411610668) (lf 9002983994349209714758)))) (node (node (node (node (lf 4630585349) (lf 9003074076237361938520) (lf 4630585349) (lf 4630585349)) (lf 15101272279) (lf 3195211) (lf 105558753935404)) (node (lf 4094009387) (lf 7852564517) (lf 981891932425502760) (lf 972868784883023880)) (node (lf 66524816023607) (lf 2007157) (lf 107215269249088) (lf 97861903990820)) (node (lf 614467) (lf 2105583) (lf 864783491727196200) (lf 882803388868755506))) (node (node (lf 5838659591) (lf 1810525) (lf 3539297) (lf 1080987063388209196)) (node (lf 7583834157) (lf 16175128745) (lf 117658683621420) (lf 846758097832935444)) (node (lf 94905178124558541550665754) (lf 16712130775) (lf 138551552344142) (lf 1062957271447273508)) (node (lf 15772377291) (lf 17249050817) (lf 1134999473395974184) (lf 972880879511273532))) (node (node (lf 221207) (lf 778331) (lf 3441021) (lf 117653516222510)) (node (lf 7852236851) (lf 9224444023324234301610) (lf 13086867502) (lf 7305793440084505690132)) (node (lf 33539064438813) (lf 16712114393) (lf 1080987068958376032) (lf 9002812839971183280166)) (node (lf 133605092909203) (lf 3522845) (lf 963862685006069800) (lf 9002956971651933814852))) (node (node (lf 1035927981128999074) (lf 1876163) (lf 105564055535644) (lf 1080987063388209230)) (node (lf 1499191) (lf 16175194343) (lf 107214598209590) (lf 972868784883023908)) (node (lf 16913006781) (lf 114852675792889672121417788) (lf 105557411594268) (lf 7453331375972059414570)) (node (lf 64327672045637) (lf 3359035) (lf 131948911902764) (lf 8117513259410799607882)))) (node (node (node (lf 4765048839) (lf 1843417) (lf 3424599) (lf 1116998268757737516)) (node (lf 7315234853) (lf 1876165) (lf 1116985077504344104) (lf 97861903990792)) (node (lf 66524816023593) (lf 8121131093) (lf 1008911880586788928) (lf 1062950674377408548)) (node (lf 1728707) (lf 140754267586798) (lf 1008898681950535720) (lf 8117540267814424346674))) (node (node (lf 1769620) (lf 68725718605909) (lf 3252619) (lf 100061195714606)) (node (lf 102816619585683) (lf 2040049) (lf 123156241842220) (lf 1062930883167944724)) (node (lf 1126003273486450858) (lf 16577781975) (lf 131954482479188) (lf 118753162035236)) (node (lf 1941707) (lf 17248952545) (lf 9150404808059149271080) (lf 8707836083671761879100))) (node (node (lf 6510092321) (lf 106390194929471084095537232) (lf 3383707) (lf 1080987063388209198)) (node (lf 4094107685) (lf 139104396091627) (lf 119857706909742) (lf 9002893894868871446548)) (node (lf 8389140541) (lf 8389615707) (lf 1135043458626453624) (lf 7748515307749944885286)) (node (lf 51133264076883) (lf 3227941) (lf 1116985074618368040) (lf 8707854102468317904964))) (node (node (lf 22542605918217) (lf 1892547) (lf 117660831105052) (lf 1098959680723648520)) (node (lf 93696104730989123407757334) (lf 13577380161132323242064) (lf 1135014320695902262) (lf 846770192460890148)) (node (lf 516143) (lf 141304224522429) (lf 131948911886364) (lf 9002857878166480322602)) (node (lf 103367511432038939215151174) (lf 3408193) (lf 864791188308672556) (lf 9003002010946742485066)))) (node (node (node (lf 145138219294724) (lf 104575551798932480008470554) (lf 3490139) (lf 119852807913516)) (node (lf 3154485289) (lf 1958119) (lf 13086605356) (lf 945863679390810120)) (node (lf 16711622839) (lf 138555110105330) (lf 1116999922857476160) (lf 909830483788398628)) (node (lf 47834057990151) (lf 8658067521) (lf 864783491727212584) (lf 9002893914660080746552))) (node (node (lf 6107389979) (lf 53332555767837) (lf 3449251) (lf 105558351282222)) (node (lf 1089973376620322978) (lf 1117024664420122792) (lf 136350381572140) (lf 7748380189865518874644)) (node (lf 1548349) (lf 13872528070710259515480) (lf 1008923977362178134) (lf 1098993765584617508)) (node (lf 129757137682628) (lf 3219847) (lf 864783492666884136) (lf 7969903274725300846660))) (node (node (lf 1400995) (lf 106390194929471083827036192) (lf 92369915805724) (lf 8265006138411358617658)) (node (lf 7852204053) (lf 16175177957) (lf 131952334995502) (lf 9002956945263654748180)) (node (lf 8389107757) (lf 16980599019) (lf 837761893560287260) (lf 9002956955159259398182)) (node (lf 64327672045651) (lf 3375413) (lf 9150593959243499175976) (lf 7969939304621831503942))) (node (node (lf 3825541129) (lf 1925283) (lf 136352529055772) (lf 103358119837704)) (node (lf 135252279746738) (lf 16577896691) (lf 102265520816186) (lf 93463857414180)) (node (lf 141300197728441) (lf 1056891) (lf 105557411610652) (lf 8117540263416377835562)) (node (lf 135254427492562) (lf 3547567) (lf 1116992771199516716) (lf 1098997064119550032))))) (node (node (node (node (node (lf 13020446866) (lf 9003002015344788996178) (lf 13020446866) (lf 13020446866)) (lf 66526426882133) (lf 3211591) (lf 1008908577555300396)) (node (lf 15704875170) (lf 7315693637) (lf 92369916166184) (lf 828753594659684360)) (node (lf 3825655849) (lf 16846315699) (lf 1116999922454822970) (lf 1098971775351734308)) (node (lf 17181450424) (lf 115457138689183988937637950) (lf 92362064101416) (lf 9002839868166017318962))) (node (node (lf 115460667506835) (lf 137453719216338) (lf 3473761) (lf 1008923970718318636)) (node (lf 7583834159) (lf 16577781927) (lf 107215269134380) (lf 1098997064119549960)) (node (lf 1531963) (lf 8121147479) (lf 119859854393422) (lf 107757508788260)) (node (lf 1777861) (lf 8657838145) (lf 1008898681950552104) (lf 9002893916859104002108))) (node (node (lf 10478164998020239958036) (lf 16980386013) (lf 3375485) (lf 1080969471201902638)) (node (lf 7852204083) (lf 16040943787) (lf 107214866432046) (lf 9002812830075578630164)) (node (lf 4094124077) (lf 13872528070710125068344) (lf 1080983770423492698) (lf 6936741474914936373286)) (node (lf 1728595) (lf 3391773) (lf 9150449844055423057960) (lf 7969939303522319876164))) (node (node (lf 88859811084653856798556166) (lf 1892581) (lf 107214597963804) (lf 8855446067257749012544)) (node (lf 11363464596172407341076) (lf 7584210991) (lf 878304194132918326) (lf 846767993437601828)) (node (lf 138551351550138) (lf 68727732019261) (lf 3087368220) (lf 6936804527508742930474)) (node (lf 51133264076869) (lf 3424567) (lf 5637521452) (lf 9003002008747719229510)))) (node (node (node (node (lf 4630814725) (lf 9003074078436385194076) (lf 4630814725) (lf 4630814725)) (lf 16711885015) (lf 3342673) (lf 981890277923356716)) (node (lf 7315234859) (lf 6778560549) (lf 1008898686447255592) (lf 846770192460890120)) (node (lf 66524279136297) (lf 68727597867093) (lf 107215269298240) (lf 1098976173398310948)) (node (lf 1614019) (lf 2056439) (lf 92364211585064) (lf 7969876243231931924530))) (node (node (lf 5838921751) (lf 53332555817045) (lf 3244397) (lf 1117015860944044076)) (node (lf 7583834153) (lf 1974501) (lf 117660831105068) (lf 882786895388770324)) (node (lf 94905178124558541550600218) (lf 16712130743) (lf 117660831105108) (lf 1098986069003108388)) (node (lf 128657491845314) (lf 17249018097) (lf 7896026211044618059816) (lf 1062952873400860732))) (node (node (lf 10551960982613844508694) (lf 778327) (lf 3506557) (lf 123151745450030)) (node (lf 3422855189) (lf 1941613) (lf 10939433006) (lf 882786896194338836)) (node (lf 68723570860061) (lf 16712114361) (lf 1117015865977405536) (lf 8117414160427787976742)) (node (lf 133605361344659) (lf 3359007) (lf 981877083783987240) (lf 8117540277710028996676))) (node (node (lf 126456052375714) (lf 1876131) (lf 107215269134364) (lf 9150593984532266614870)) (node (lf 30239992635415) (lf 131957436268774) (lf 981891933365026870) (lf 1062940778772611108)) (node (lf 532543) (lf 139105067180221) (lf 5637505052) (lf 846770193803214890)) (node (lf 51132995510293) (lf 3391803) (lf 136347495284780) (lf 9002956974950468698186)))) (node (node (node (lf 145136138895364) (lf 16711950553) (lf 3490135) (lf 1135012667535654956)) (node (lf 7315365933) (lf 16443613413) (lf 1116999921246863400) (lf 972875381952888840)) (node (lf 106115288719529) (lf 8389566549) (lf 1008913531800387648) (lf 1098979471933243428)) (node (lf 1459221260487139394) (lf 8658067577) (lf 1080956277062205480) (lf 8707709980683172020280))) (node (node (lf 1769656) (lf 51133398294557) (lf 3375481) (lf 963870381587218478)) (node (lf 133603213631667) (lf 16712081577) (lf 123158389325868) (lf 1098959680723779604)) (node (lf 137451571470514) (lf 16577781943) (lf 136352529055828) (lf 129749620490276)) (node (lf 1810629) (lf 17248952513) (lf 7084387486198430908456) (lf 7969885260326791331908))) (node (node (lf 303139) (lf 106389051217826615441096736) (lf 3408255) (lf 1117024657037197358)) (node (lf 7852236857) (lf 16175177963) (lf 119859854393390) (lf 9002902902068126203924)) (node (lf 35738221912093) (lf 8389615675) (lf 92361929850908) (lf 9002893904764476096550)) (node (lf 48933972369477) (lf 3309861) (lf 8265105207707556298792) (lf 9003002007648207601732))) (node (node (lf 2751782921) (lf 1892515) (lf 119859854393372) (lf 93461307228168)) (node (lf 101717107957927) (lf 16175194349) (lf 864793393975787578) (lf 882798990016725028)) (node (lf 1581121) (lf 139104664527037) (lf 136347495268380) (lf 8707746001783609655338)) (node (lf 103367511432038939215151126) (lf 3440961) (lf 100061195714604) (lf 1062964968028782672)))) (node (node (node (lf 5033517067) (lf 104576584825608357357961242) (lf 3318163) (lf 123151745450028)) (node (lf 4362461229) (lf 2023655) (lf 100066497314860) (lf 1098986069003108360)) (node (lf 12953526441) (lf 136355885498596) (lf 1135012670153392192) (lf 103359462211620)) (node (lf 12027736546106338197510) (lf 8658034801) (lf 92364211601448) (lf 945857082321141816))) (node (node (lf 10478164982626875818004) (lf 68725987057693) (lf 3506553) (lf 105558753935406)) (node (lf 1089971177395601554) (lf 1925227) (lf 136352529055788) (lf 9002758786880050085908)) (node (lf 4362575931) (lf 13872528070710259515448) (lf 1080981571400237142) (lf 990910671452045348)) (node (lf 44535523139655) (lf 3178761) (lf 864783493069537320) (lf 8117477227315245695044))) (node (node (lf 1466531) (lf 15101296856) (lf 107213658325020) (lf 1080969471202017344)) (node (lf 4093943829) (lf 16980517101) (lf 131954482479150) (lf 9003001981259928535060)) (node (lf 8389107741) (lf 16980599003) (lf 864783491727163420) (lf 8117540261217354580006)) (node (lf 51132995624981) (lf 3391797) (lf 9150666016837537234984) (lf 8117513257211776352326))) (node (node (lf 12416524455) (lf 1990851) (lf 138551552344092) (lf 107756703219720)) (node (lf 135252279746726) (lf 16846332147) (lf 107214866645050) (lf 945849385739436068)) (node (lf 12953551032) (lf 1056887) (lf 117653515911196) (lf 8707836073776157229098)) (node (lf 135254427492550) (lf 3195205) (lf 1135007169977434156) (lf 1098999263142838352))))) (node (node (node (node (node (lf 1409359877) (lf 9003074072938827055186) (lf 1409359877) (lf 1409359877)) (lf 66526963769431) (lf 3342663) (lf 1116994970222805036)) (node (lf 128655344099490) (lf 7315693605) (lf 107213658685480) (lf 882796790993436680)) (node (lf 8120639543) (lf 16309182643) (lf 1135009371618508858) (lf 828760191729549348)) (node (lf 565315) (lf 2105595) (lf 819747494782402600) (lf 846774591849726002))) (node (node (lf 5704491029) (lf 137453719216330) (lf 3490145) (lf 1117010363385823276)) (node (lf 4362444841) (lf 15503777959) (lf 10939433004) (lf 765693303332306964)) (node (lf 67623924949035) (lf 8121147447) (lf 123158389325902) (lf 945863679390810148)) (node (lf 14497136836) (lf 17249050865) (lf 1080956277062221864) (lf 8707755018878469062716))) (node (node (lf 270363) (lf 138553499295962) (lf 3391869) (lf 1116998268757737518)) (node (lf 4094058533) (lf 16846250155) (lf 105564055535662) (lf 828743700665794580)) (node (lf 4094124061) (lf 16712130777) (lf 1117012567442522202) (lf 8707628905994274553894)) (node (lf 50033618231379) (lf 3440925) (lf 9298023796645367906344) (lf 8117513256112264724548))) (node (node (lf 1035927981128999074) (lf 1925349) (lf 102265520603164) (lf 9150666030031676768320)) (node (lf 11363716799950966112292) (lf 7449731119) (lf 878307492667850806) (lf 882796790993436708)) (node (lf 138551351550138) (lf 114852675792889672658419804) (lf 100059182366748) (lf 7231970447087142141994)) (node (lf 64327672078421) (lf 3506487) (lf 119852807602220) (lf 1098989367538090058)))) (node (node (node (lf 2617319431) (lf 1777879) (lf 3359063) (lf 1008911876090232876)) (node (lf 59926403964965) (lf 1941733) (lf 1008913530189774888) (lf 1062942977795899400)) (node (lf 8120705081) (lf 8389599349) (lf 963877535526600768) (lf 846777889042399268)) (node (lf 1630403) (lf 2056431) (lf 92364614238248) (lf 972875381953134642))) (node (node (lf 14564139157) (lf 68725987057755) (lf 3457393) (lf 1117024657037197356)) (node (lf 1466419) (lf 16175112361) (lf 119857706909740) (lf 81369229459476)) (node (lf 138001394393259) (lf 16577880279) (lf 119859854393428) (lf 1062958370958917668)) (node (lf 1663173) (lf 17249018081) (lf 8264961092519480180776) (lf 1098981670956695612))) (node (node (lf 4362346525) (lf 778319) (lf 3539325) (lf 131948912214062)) (node (lf 7852154917) (lf 68727060930605) (lf 13086916654) (lf 7748515297854340235284)) (node (lf 4362575917) (lf 17249018073) (lf 1135030264486920288) (lf 8707709970787567370278)) (node (lf 1089990970954113218) (lf 3490079) (lf 1008898681950863400) (lf 8707836088069808390212))) (node (node (lf 1384489) (lf 1925351) (lf 13086867484) (lf 882786895388639240)) (node (lf 93696104730989123407855654) (lf 1974385) (lf 1008913531129298998) (lf 1098969576328445988)) (node (lf 516155) (lf 139105067049149) (lf 119852807585820) (lf 8117414162626811232298)) (node (lf 64327672045589) (lf 3522875) (lf 138546786975788) (lf 8117540281008563880010)))) (node (node (node (lf 1188972292462395396) (lf 2040025) (lf 3359067) (lf 5637783596)) (node (lf 3154468903) (lf 16443547845) (lf 1134999476013858856) (lf 990895278289027080)) (node (lf 12953526455) (lf 1135043461982863588) (lf 1080969474624847936) (lf 882808885621522468)) (node (lf 1459212463387459588) (lf 8658067569) (lf 1116985074618040360) (lf 9002857885863061717048))) (node (node (lf 3959660571) (lf 68725718605853) (lf 3408249) (lf 1008906378532012078)) (node (lf 133602945163411) (lf 1974441) (lf 131952334995500) (lf 7231871355800711905300)) (node (lf 137451571470506) (lf 16577650871) (lf 138551552344148) (lf 134148203872292)) (node (lf 1941701) (lf 9482761497348356702400) (lf 8264979106917989695528) (lf 8117459212916736180292))) (node (node (lf 319523) (lf 106390194929471084095537184) (lf 3506559) (lf 864793388674187322)) (node (lf 3825508373) (lf 16980484331) (lf 123156241842222) (lf 1098959680724140052)) (node (lf 68723839311917) (lf 8255135803) (lf 92362064068636) (lf 7969885243834116915238)) (node (lf 64327403610195) (lf 3326245) (lf 9150548923247225389096) (lf 9003074065242245660740))) (node (node (lf 3825541157) (lf 1990891) (lf 123158389325852) (lf 97859890610184)) (node (lf 101167352135846) (lf 17248952557) (lf 878307492936286266) (lf 891806189405683748)) (node (lf 4362575929) (lf 9445872513900345131228) (lf 138546786959388) (lf 9002893906963499352106)) (node (lf 1108004270019068102) (lf 3506497) (lf 1008906378532012076) (lf 1098993765584617552)))) (node (node (node (lf 12013707411) (lf 104576584825608357357895706) (lf 3375457) (lf 131948912214060)) (node (lf 7583686701) (lf 1892551) (lf 107214597963820) (lf 115454224498696)) (node (lf 16711688377) (lf 138554908754148) (lf 1135014321366990912) (lf 990895278289027108)) (node (lf 126458200121538) (lf 8658034785) (lf 92364614254632) (lf 1098979471933440056))) (node (node (lf 85837127663781805736280084) (lf 68725718556701) (lf 3539321) (lf 963875879145439278)) (node (lf 1089973376418857106) (lf 7181262891) (lf 138549404860460) (lf 8707628896098669903892)) (node (lf 35738222026797) (lf 113643749955258445950812216) (lf 1117010368419266646) (lf 1062968266563715108)) (node (lf 61028197556295) (lf 3211529) (lf 7896071247040891846696) (lf 9002920942854914785348))) (node (node (lf 3020234789) (lf 17181712604) (lf 10939105308) (lf 1116998268757852224)) (node (lf 7852236837) (lf 1135039063399416036) (lf 136350381572142) (lf 765703198936973348)) (node (lf 68723570745373) (lf 16980598971) (lf 963862685005709340) (lf 9002983976757023670310)) (node (lf 64327135158341) (lf 3424565) (lf 9298239969427482083368) (lf 9002956972751445442630))) (node (node (lf 12349415590) (lf 1990819) (lf 92369915838504) (lf 5369004040)) (node (lf 135252212596902) (lf 16443662547) (lf 963877535123947578) (lf 972870983906312228)) (node (lf 140750441906360) (lf 1007735) (lf 131948911902748) (lf 9003074050948594499626)) (node (lf 135254360342726) (lf 3293509) (lf 864793387331960876) (lf 8117540285406610391122))))))
set_option maxRecDepth 524288 in
private def p12726 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1852432c565014a15aa431c5c702be15721f3c24d07cd196613e8658909b0e544264195851a065201dc20700752176028885c808308c40204449846a1122152c23505490fee12483fa90c30ed40c2419d874a06723b6c09101121db2241c483013a028423f44838906026c251485f85360a741c9484d84122132078c32701e121761188256907f081c41f466d84920934336485b816203a242cc38b071e0dda42bc3b1109d010601c80510081196e027865a907f0e7c41f48558b96081c2e7485388720cfa2e4c5c90b9e07042e84851873e18a2214c01f00510b0e007842885330b740b54013837a004a0c4c2c305bd004e009829903112106193841a88870d5c4208442909f047c0c2484d849208e418683fb104a0cfa425c11901f907fe19b81fe90930d2c18e4199851a00340cc43d387f210fa1ddc26710910b461e982d083170eec0c5437586ea0152424c27706311b1e15f818a87ab0a9c036437587aa0dd40cc444f82a605b21ebc16f06aa0f3a0cac00d032a0f5c02a4305876a0d82181c305060503be19380b1020e03ba1d9c6c70f3e038c388425f8766097a220c22f06a60e64028844f02ba1102423c3630449211619a80fe86530ca40168064825b057c040812c90871c8403c869890830fb422a462980a200e4118845788ae095a2b7c56f0c5208c42bb456f845e08f42b7483f864a0cfa41bc02d106d20f6161808490770c0418e4433807208d440b43e7805a0ca402683e701e102ee219883b0175021e163808686d70d4c1b5483b860a0892221c0b10885110622083689073064c0c88222906f0ca4078483587960102419c0390439209e413807e90630a4418e4227810a0b241134827855601b414083310cb1205620c842090230ed40c14297852e0c721bcc2dd06f10c0e1818392901f0fdc213825a8cb700dc0a08040889f08f41cc80f2825b00dc1aa812c87530ea432d43d787ae1002114c36304510d8608e818481730d8405c813887970f2c22747b185c20be23a9c2a100d1196e122825e88b30d8c1134457878a0102229c0370081112601c8353038e0872220c447084110ee109826088630f3c20f442d851e0aea202c05908810cee124840480770c9401d418784120cea00ac187002910a6004842c8837082441342a584960a921fdc39f102905b60b6881084b3061c32d421f876a0be20d4c24b043d03ce124825880cb05c4079405780ae01920c5c18b035103be0b880ee833b05b4407417982da05e20ccc187033106560c38194831306240ce421b8496086a1fcc3fb07f10fbe1fd83ee87d30fec1f4404d885201321e4c42907910fc6214841a87af0fc41eb43c187e20f02217c431085d0f7e21d83de882710ec20944478892111a20cc44908310fb622483ec87bb11241ee43cf88a60f3a1e6c4530799105e2298416881f114c20743eb88a60faa1f0c45307c10e1622c838488ab11541c2445188ae0e121e7c451070901361e7804c879b0f34026412982de04a2095c16f025504b60b7812c843b092c10e41f3849a07ca0fac24d03e9095e124825684a7092412942558492095235dc0530d75110e0b784428107016c041408580b602120d6c1910359035602e80d4839f064c0e7406d80b201b205ec05d017902ee02e80ba817f017405f408780b6021a0cfc18f033d10ce02e8432882b10a420a43e588760f9235bc6b70f611aee12483a504ad07460c981d08d6f1adc35d81f10ea51ade0f181df0d6d10460f187c680770e7c126803b038e105c20c84530892107c2088815009207d2417c39f041208ec4118051085600fc1e5c3fb079500ee01d8357038e0872416c35f0265096e124825a9057082410285d490530bac1748280904f014411d833b84920e7c40a833b104b108c21cc43b0871208e12480510476095a410c6dd0faa0784402430787120e341bb41d1860e07423d8c6bd0eb607843aa47a58d921ec40f087a483a3008c0e84441874e11041518280854b00e40e3821a85470a941518392903f064c01081d0903b0d7c09a4441874e110240dc3ab030120663dc87bf037a1f0a033c0590542019a09bc35f026d10761ca830f06d1065e0c3819687ff0ecc1304375883a0ffa14ac29506ea0c6240bc027007d2056104825690270eac0c14811873605e21a4c34906a20e4a373c6e705160a1c3eb46e78e560a0c39643fd80f201d437340f182e203c200ac00b033200541dfc3bf07f9196e00581988cb3001405b80fa878b10841adc44907890d661ad8359050101a602c806880d70164035465785220d3415d421f8072087a301c3f7084f10a4213444386ae00ec095444185d20e4a219c307004602f2216c07307a3015400b83d1077f110c1df43d387a610cc216440b866e03ea17ac2f705ea0e4a204c33703f51016028804d04ae0f34229841e868f0d1c1a783928807110420443b98772100a1ddc40b077610121ecc44107b10c86010802886370a3c17c40d5803e02f2069c32104d20c6a030c061029e04f43018605045a1802030c06101a60514306822d0c1d034e32d822d0cb1018630581450cad015602a8060818b016413880b500d9030e0608811018a1c8c06187888183204c06a80c101a61c32062c0c501b21c22408c8111027204c06580df0e0d204e38a80c70f0920463878781019e1e5a407c05302f1) (ReplayFast.packedGroup 6 0x1dfc0448742816b023437940a38126022435f406b82a210ca024c06b05660122035c04910ae0ae402340658d1201e43744049895a028c0248065056e21a2032c049014601940358209056e0f6a052c05900fd01ae051804900ca01ac3078571021e0e84189804f02a205e407783f480d7028c02480650886029417582e9071e0e440358101021e178c07d80f9094a15ac42582810832031435780370bfd01ae189839f071e0e2c03580b501ca159c2b58577064e0cfc21e843f084e0fe435d819d045604ec1bc40e586260e7c11d81c9104502d6035831305d60ba41c783910232212c07d80f9015e039407484610ad60a0405a8301018a058c3cb40e986260e7c11d80271046170c21184a507be0a0420c80e881cb05ac06986150aee05443cb40a5814a03940ae81708393170c21188530be505c62b280a10ad50576189839f104a208a077c439068903962aa858b0b0a08ec0a885c6814b0444087858a80d717bc052856a80cb0adc1e6404981460bac174844307160e441828185022e01ac024862d0c4212d403282010406189c0fd8033039600a2032c5ed0b2e061408b85fb00c605cc0c18575022e17ec310813b0202014411d802700ca05843038037016217841f383c70c4e0f7c10780e5017701e434540658c4218c4069831502e1012605180bb060a0e2c0c282eb022e01ac0c1839100920804104820502521892024c117020205742b885650aaa159c1cf8063064e0c4c19f843507c203bc032856900920584426857682bb04ec08b81010626009c0ae8161039217a42c985f70c0a018c42d83e301dd0726189839f10461abc2118037087221b42f8415d804e0c4c08080d302ba17a42c985f700c605c61e5802f0ebd05761cf8823047617aa05dc61d0bca0e2c0c281170bea0c142c7806308860bac174837d0202060c1c8856d017608041038619025300cc19081fa817701442fa83270bca05cc1cf824902760e3c170839102ba188c0b08601006e05c405880ef02520f9c30d83e104ae186421a822b03920cfc05d83088147028c317862b0c3e10142b945ef847221e2202c38b080a1844104823b0b87043c41a440584120e7c0c28101022e17e41938313067e10f421388230ae50f76138827705d90f361ee858e827b00dc1e640b5827a04ec1c780b5080a05442304405871e0e44414840500ba03fa09ec151027a15a220cc13b028e17fc05ac0b502690f761ee860a87971ad403886bc86eb08fc1e540a5872a205a051c38b08760bbc05180470572028c1ba80a30ef221c4189820907460e444328823084610e420c85c3014a178c43645c381f610a4018441985de011c0808119067e0c9c05241298162108c20f83e507d603bc04b8128814712b41c583610716060c0c2811f0832058409d81010e7e170c43e85ef022e009c324882f014600dc2c4441986c2040439f85c310fa17bc20c839d0412205e028815c8bc300dc0a38816814b178405285f281f3016402e80f8910b0b140424825904a0d120aec15d047a0c3c44282568bdf155405185648833166405185ee849b0934224835308321152443c29b057521f62c980a30bd11de62f280a50c151cfe2f680a30b2d170e2f280a30b1d16f61ca830d067d12b61c5843a893f064c0c784ad03fe127a2cfc5c308690c26185830883ef064c0c781f6896b12ec25e8280894f12cc25a828086fb129c2548280868b0d141be8340886f167c04d809d0b790f7605085e487b71cfc2c9433d8ef221f2073c0b1064e039c19e83db0096221a19ec0e707b60f741f5843702560dec19e488787c203c21ffc21307fd17ae211843906260cfc2f588858846108421c8447067e0dfc20e46498bca17b42f0820906260e7c193833f087a109c41185648b8f028430185928b5722142d5809d0136171a2d5c649014e16aa442c5ef0b32028430a477d810a1bfa3bcc0930ef11bfe3be86fe90a70c9c42943cb86d20f2c01f459f8c7a029c2cf47798ef2022439a45c1910a026c2e048858c86029c2d245c1813a17022e2c5c5014e026c32345c58b5202742e2477d8112024c3be487982a6180a434c5970c2602842f6473f8bd20284307468f81121a3a221c2ad10d107d601681f482e305c4221445380a2052c22946c18d82022435a40478e7e02a4023483582a2180a1bac60f014a17a2006c00d06e91cfe054873e885f07042c940ad807220d41b54047815a10bc30840438086011c022473f815a1652357c027105d198e21a833c8b870f8419445a78e6e036c357459b874618a21dfc6650b022144331437784860dda054c3bf0156027c054859a877f21e42e1809d0b4d006e1df801a8dd71a0403a86ea8dff1cfc04686fe9107003c21243e387ba0f8a440c68310ff023433a487d8e6a023437d487b82f20f4c1a146538cca02743294879814e026c3224877872a0c3c19f48758bc617ec0818612901f014c4074873841607f2438c61310df02942f645e3820e043c2f940ad8bc60294056858490db0c9c19f46038d76180c0ce480f874a203c0ce486b80221092218c357086121a6133826505d917f619383428bd70c9c2fe442580161092217c0a10bd5109600b83bf04b1096e412825a85e7109421782f28bc7162c05185e290cf219c333809d0ca9219e055809f0c8d18264338153027a1822433c5ff0292)) (q (ReplayFast.packedGroup 6 0xae20b840f025a147c11085110992142c0fb851502e60bac10082170a1a146c21b839f038e08b417680dd030e11b4077818d0326012c015821b037a1fd4141824d8d3e00543e041f7825a0ea428f412d88da10cc264817303ee146c21b839508ba093412b845507da04b42524257849e142a126c2570a2a0934105850e849b07dc28d839508ba13240b984370326064427b82290a22093428644338322064c1aa843284af11740fb851b072a10dc26481730322064c1248051047a10f412b841f084e11441eb843288bb1324173850a887b081c10ac4350a1d07de10a851500a20e640c881930a1a07dc11484f7006e05341aa837483ef143410a85150a2210f40fb850e887b08f402883990406112440a8256865711a423e83e308c903ce195843d08f9037616682dd0a320b8c0e080f2819b03740664457817e0fbe08b83ef01f5082e0c78193041607e2221c3ab03090e8e27781ff0a750e761ce854d074615421cec39d073e152a21ec43d0a9d10fe23281ff08e510f6118854886570cac11b823d0a850cae23b822f08e90836106823f047a14c2106c471047211da0fbc20d065607da21bc18f03260c9c19284e703fe143a1bac027062a0dd221ac18f0326083c0fc42218322064c1ae8220886713dc1a982290a2110c60c68193085f1ffc3e681df1011106616681ba881b13ac0ff852c81c30ed408b81848193032406f80cc8193032435a80cb0d51032606480e10e19101608b80f687df0e240c24023865a008c20443eb8412080c2eb43e9865607ea108c32b042207ea19bc2dd05f10cb619b80fe81bb033c06f80e30d85033619680cd01ba1e22196c6c9018e1b1208dc32d02350ec608e817c815b08dc056417f876205fa1f3c26508590f8e0a480f087c307dc0fd802100090f7e137826705750f4e1e987b487b709d413682ba87a71f8c0ef87da81e3041c058832706aa0e54187866307c20fac07843d1846a20ca1e6c05108ad05fe08f817e848706ac12182d703750886121822087970a74197828086670e9c17c41fd802e0f04206412f866607f2043c12f010d0f1e1e385370626154a1e3c315061e14d217dc2fd05f60e4a1d7c35f02710d9e1a9823306cd046e08d80fc871f0ec40c2438b8322063413c826b05be06ea132c26504de0b7a1c2c38f070e0be210ac215075e0982185c23b045a160a01dc22d00750a9e166830a844b0e741124069854e01a21b0c3850b290bce17983610d690bce0ef81f10d6103ce1d182f301e50e16217858c86fb007436343798c3e18740e0861683c7075439d410d822604342f941e183c219bc33881df0ce507860f181f103c21a8a0f1c69d03c61a6a1b0c1e10e750d1639386ad03c61cb21a1c09d0b390d060ea81e90d45006e12c800b00350cee19d87cf0fae075c3e4433b867607540f488068677202c0ef880086530a242124321851a21aa185c2850dcd0c2636c81df0da10bd6146888285db0c940f942eb831e06340d3425b873e081c12d883e825705bc193810701620e141f483ef01e303c4025812a85d30f4c43b400d851a0032170c04f02a20732160c791018e1cda14dc71d0f0e033c3d74225873e0e8433241cd874221ea0bac00907a104f6008800f0ead04a63e880cf0f1902be00f80af000903161428424815f09f405e402d809200b404e80a702ea03141c78391095a011c2e285c1086e0bd410480af041e16841928557083605540e48851061616ac2d1824310b100b61c5843b0059042e3478682805b110c062802d110d02be024877d058a1bfa016c0c50092110c1c7838b07220bac174808500d20bd405785c5030a204408b813b025200b402f8881008b01d4376808d0dbd00b633685a9092a124c2ed85b30ba6175c0b98829005a158c0028051004e08ec05c80450b7204f41e140af818a01241748085071e0e4417a838b021606140808117025202bc04d81cd0ca218dc326832500be0c4c1028881068201d42cf41cd8092026c170804907160614080839f013607341928343087a10d421383e10536208c11285788537026c319822580be0ca403a8880839b192c31a829b0af902be1c58185022e0404062838f039a17542d785cf064a20ac1898341086a0f8441b80af016204e42db4129841e04a20e6c0c5039a081c10485ca839b204409d838b030a045c0808443018a0e7c0e685590abe117422d85fd1052001421a80b907c2156c0588836839b0e7c1c7805110a20b041928343087a109c4118257090a121c2e6822b105200140e68224858316b42e5829b86262102085c04905d20e3c1c882f50b8210dc104877d041e042c192829b01360c4c20d857a85370c4c20d855c821716fc04d863e818b0e2c21d8049018a027405582b707160d841c8865309b6137418480490156027415b86550c72042c104864e8217042c0a7819d07ea10e419383a5067e0c4c32740c5818a0e2c1b0864307160d8415b863b05360bb41608049110a0adc1c583610c8a070419e4309823203ec018801f00090c061078034818b0adc024809f05360bb416082c504ee0e2c1b082b70cce01242218661063a0c4c062808d01261c12170c209040e192a0e5c0930ee10726186841a82e31db438e808b0df50316062804881f30924218885c81df08c401c833a81d3064c423854881cb1a9c04686b2818b) (q (ReplayFast.packedGroup 6 0xb9c2288415025902fe109818f032607fc025803d061a000c074827d04d60c5c01d81910a0614ec1148543038e1fda001c283007a03a402580dd047202fc2118439078e00ec0c88193000603c4272822909da110423240f1864e041c2de4003850600f4074804b01ba08e405f842b07f20674015827d000606440c980f10452115a078c283007a03a402580dd047202fc21583f9033a00ac2108447084610e4213841f078e0e7c077824f01e20dfc1c0838306a610cc07985bd0222122a079c3050a8a027c25840f1822e0da409d815b03020ed41fd40dd878e094402580e904fa09ac18b803b007a0a0c0c78191032614241148549045a02fc211843901ba041c27981ff0a82071c123880481df053402580e904fa09ac18b803b031a06440c980ef0f861fdc0ec816f0ff903be025803d061a14aa025c521029a03bc29b8193032200ec27e82290a5e0d4c125803d072a012c07482830a6208bc05f841f079e0b9c26740ef82e6133a074c03b007a0a0c0c8819301d213f429b8229072a14bc0a6853108e218a40af84a881d3053407780e9007600f40c88193048e08a42348503086a13fc192841a81df00f41868193032200ec284822901d2091c077827d04d60c5c141818d031e14ac0de821307a503a61e380e904fa09ac18b816501e6064c078880481e700ec0c8819301e608341f640f181d203bc13e826b062e03e40de803b0322064c27c822901e1059613e826b062e0a0c0d481f503b205920fac2830326084c40141a984fa09ac18b828303d60596109843081f3063c0c980f903d6077c3ee40f9831e064c3ef81d90fc903c607881c70a4903c621a852281d303bc13e826b062e00f40c6818f01e203e40b281a9061a11f407482350f6e06f429541a9831a064c3ea87cb043211d411f80e882cb09f41358317007600f40c685090a020c3411987d481f309f41358317007600f40c6818f0322064c114850909f20c3440c40f184fa09ac18b803b007a0a0c0c68191032603c43e587c5061a1424114816481e309f41358317007606340c78191032603c440c80f902df091c11484f881f309f4135831701e20a0c0c682130fa103c601d803d0322064c18685090452152412381c702dd03be13e826b062e06340c880ef078e1efa077c27d04d60c5c14180f9035207ac07880ee835303e413e826b062e0a0c0c881930fda1fc40ec80f181e20596109824681f309f41358317007600f40c8819304521424234830d047e1fcc120850300a210d427f8325030d03c60c6819103261ef43f581df0fe502fe1cf8252807703e401e80f108e20c3413e826b00760c5c0928003031a064c01480bf02920cac3d283ef02c903e601d847d01e300ec01e828301e214dc07c814d0a9e0e7c028824482df082c2a0414d84260baa07cc22b046a20e42a440f181e208ac11b823f107214ba078c14d007a0e541aa803b024a0a0c13e800301f2012c1e380bf06d203c422584eb08720cfc08783ef005503e613e826b00760c5c01e814d061a04940c6819303ee05a43d2403b844200ea025c03d031e064c0d4403b875200f407c803b0a8612c41cf8283031a064416e81bb08ea08ac01b814b079900ee07c803d00760e8c16e835704960e9c092816f031a06440dd822b00960e8419b83c30f620f3a025c02b005a012a01dc03d050600ec23883d7046210841ad8453095100ee01e803b03ea10d423941f5845a00f4141805103ea0f5a07cc03d01f214cc2a58545007610d429e40f9873a03e42978543050611d4028823b048b208c0fac42106b6178207cc39d02de00f40c7819304960d5c07c83a30a620a1c22883f103ea13bc0ff853b038e0f4423b41f584960e74143803d0746114420a8531050604b609684350a7504b60e381f481f303e417182e5099503e61ce803d031e064c09680f903530c94193840c81f305bc14180f908e104b61ce812d03820d5c125816f007a0a0c1168253083e10841e7835b073601442f0412d82de00f414185210076103c19380f908dd00f6096854d0a6a06440c9803d04520884282855306aa0e6423d8051029a00dc1ba403d8a8e09f4135831d08f600e4096854d00a214d41168529050607dc013803d07860d6c20b8421104609541bd83d1035206f40c6818f0daa077c365412d87fe0e2c122847b0aa612f40af84e102e60e2c12285530482151c1a9824b072e11ec1158551025a14d40c784bd059e0dac226844507e20f3c224832310e614fa1c5c3a9071502f613e800302c2207405e881a87af0e7c42e419d82a6043c0ce42d18322064c1e783d706a60b42219c19103260f3c1eb8353098a08a426a43fb84fa09ac13c8273096a0fec25c43a3831e064c192832707450e5e1cb83950aa1103e0c7819309d207fc29143fb893605cc1728451064a0c9c24f43ed8452142206ec39f0506063c0c9833f107e0c9c06e439b831e064c1928327087d0cde23b865b0a050bb60b984d885a3150c1148502850f0b8c293428384020baa05ec1170179095e0aa84a6843713fc1148538842b0d4c1cd836883ef000c014405580120a1c168805481771bac03880ba825b0b8c29440ef831a06440c987bb03be1fa206ec4f303fe1502025c3ab066d00ae0fb851508da014410a802b083e04b428f82210a2207dc28a82eb042e143428d822d07f5) (ReplayFast.packedGroup 6 0x24404580950de220f4389412b803e0012093c55d013a155a08dc11300ee01ec33d41138e1e02240498765107a1e52081c36d10bd036e1c4839105f1035e06b80db0e6d03e6049808d0e01029e053809b0c75033639987fb019e1e3a012c0250009032606680c90d5503ce07980f90db607ac36740f983b2076c36940f386121b72011c023000903b607685d281e306f400881fd03850156178805481df09a415d40ed87d6176a05ac29f033d0156049807900a9014e0298207064a02d2074c2091045039e16a82db013101761ae837680b3017402c80f7093900f6250803d095d0346164808481931c8c0688708818f0a4417f834d063900660038018816b043c174844e8007000c1e540b18006209a057c00306b1001600180048133000c1404015850a0052035c1e700d5020609d80c880b709fc02d405f821e0b8202dc3310cb1013602e80ae8083017402c832d095612cc13f826d04f609d410380c6807f00fc1d48040807f013401f808b011203ba01fc039009a026402e805b008220b402c84a10966092440984a3090600fc1d280e7024e01fc08c8121093a04ac25d404d8082204c031805f0966017c040824900ba016c020882d007205cc02c84a308be00fc02983a5006e1d143b180b1009a0fdc0bc810100fd02c602e805901da127408c80f68103017c02e805b008220b4250405f80ba016c020882d00be020408184f480bf0104409805b00be052c37980410072027404f80930a2e0b743b840819026010202fc03900be027c23c405f8072204404e846a808303e411580f1016a010401c805f04be03a404080b108cd03a6136827b00820b7c074805b01e5017e07c80b500be044c235823d0a25044e0208103813a00e207cc0f10082017c01c80f9013a13d207cc0e9008200e402d80810ede03e40dc877081f3016c02080e90072020404986f281e7072c37940f180ba016c09840e9816a010402f815702be11aa05ac0410072017c04e851c8083017c02e805b097e02d40988040816b02d4079812104fe09b418c80f101d103ce05280b481df00e402c805b01dd03a601c805900b603a2078c0e70072016402d80cf01df1bcc04b86e481d31d4404b877281cf00e402e805900b61d8c04b8748818f046c25a40418082128a05ac05f00c502c611f84fa80c7120c01c405f80ba016c1d880e908fe017c09983870169017e0748039018e0ec423f806300ba0164250805f01621d22063c811018e039a074c0e90762204401c8491013612da074c09f0071039e01c84f1013e1272063c05d00b2101205ac03904fe01741368059097e05fc0c084bb0632045c187849d00c61d2c3a880c70ddd017e02f814902b6128202fc4bf028a141a027c3af02c501060a184a0807f00fc22f8141094100fe09f815508cd00e601f805f008200e401e81668083013c073805f098e0ea426b83a500820d6c1f980ef02f101061d484d708c600fc073805f0081013e02f84c7009e118a01cc4e309a600e423140418082134c01e8162807f039c24c805b007e02d404481ca816b016c05a8720807f039c24c805f098e00fc05584da81cf126402f814f098d00fe231849900b606e416e825f09c6135c11e871f01121dba01cc05f098e013c07383f3088e0fdc1f883c907ea0f94077815900b200e411b835301d2107401f821d09be03440e2811b0422130441b84d081df017c2638059021e040c26f811b098103a611b821481cf017c263815300ba01640b68101020603dc260408f84fe09b4424405f80ba016402f84050981017e42b80f101de03a4261827f00ba016c26f805f0162041c3c287810ec21c1c14a8783011e126202fc4df01e203bc07484c302020474240849900be039a078c0e90986051c23140ef81de138c1d5818501d2130c08b811d0982120405880f100be1262078c05d00b21b8403a867681df215c18784de81d3017402d813109320584271805b08c609fc000826d099a0c7c0148027062a1b0206ec0b3027102fe09a8131058e021205ec82b10a901ae0f481d70f8d012e0f381e503a61f2a01ec05d00b60d8c09c403b875a213a001c003042e0baa015c40306f9000e0a68003017e00ec015803d056e152c13e826b04f209cc05584a6807b053401d8003017e00ac23b804f007a0e8c141827d04d609e4139848f0226095c0e6403b807a02fc0018221050600ac01d852f08e208c42e1403b800602fc0158053086a08840a6803b0506037435d842106b6012c078806b08e5012e0a680030442037405f802b00a600f4192804b030d00ae05e802a817f000c110814d007600f4141818d032613f428184690a0202fc27c839f104610d4211841f09fe104c20b832503e60a9420d819b037a0c4412640dd81ba08b411d847481bb11dc11a8542817f000c110803b09fa14040e3843509fd012e189803c8007012c001814d0a9d012e0a680bf009600f41868395000603bc12780e904fa09ac18b803b031e06440c9850305da0e8c114854306ce1f6422282d1037e1f9a05fc191031a02fc1158418817f02fc0a680dc81e306440c9821a81bb012c01e830d072a000c077824f007606440c9850305da0e8c114854306a60da422282d105ce136205fc00306ca0bac05f814d09de000c0c981910076140c1148543007a0e8c176839501de093c025828309b2)))) (q (q (ReplayFast.packedGroup 6 0x2c01383df010a0cf4026800702f610ec08b8067011a01140088015005a00640da8323001217242ee80c70ac100460058027000e013402b817b10ae10ec08b806707be02140468045002200562ec809f0b4900460268057000e05a442b800b004e0f7c04280a302f610ec08b8067011a011400280b9067a00b402180390022035401781390b921bfc1c683e107d50046005804d00ae045c0338857004e0f7c042808d008a005401981a5001200442e8403980ae215c005802707be021419e804d022e019c0468045045606d400485dd0b6215842ef832700a20c3c0c385d0804f009c16e802703660aa41ff883d051e015c42b800b000e04ec0b482d5012a00e404d848d059a06e416a84590126025604c80b90009024e249845b092e1224048c39f00a202b2013c05710ae009a022c0790089022e081842c80bb01741ae885f0cad022603a86b6809b002c02b8861071e0f7c2218185070e0e24003808500621d4c07e8169009a04e202bc00b01520acc00580a9000e0a64016800b015602a2005c08b00160474052807f000a031400f83ee8013023404f82f1001202243ba80570e8d022e005811d0061021e144828d054e1d0a021c29105f60c62013c02d043d002e05e8007010e04040908119004e05ac1d480a70016001c0b1816b10ce027409d804d000a0ebc010808b01a208a411d82090126180c0484027810e048405e803310ce002c003813b0426022c0538225004e08ec07483c50085021e003803100fe02f401a816b02c60d7c0728087069e00a406e809481cb001c005816b0752029c43382a1013a0014036801f01f6022c19180c78626106a062c2a100d902f60038299056a00b4055c00705f20e9c0b54087810e22141a3409d8072027c04e40a78ca602ac04f8642813b00e404e8516814700e404f809b0921025e05e80ec8127001c09d80ab013e024c098864310a2190204ac2a300d9022e0458661013a193a005c09300161602049c0ab013e15ea048c00702760efc098408d8216024c43f401986de0062045c0ab013e18f203dc0170725004600881ef03da1f5c049872c802303e4008880c80d307b4079403f81e607c4410402b817204e41b181ce80330dcc1c94017866a0cc404c401581460392008c1f103de1f4a005c09d0afd002639586830dda01d402b4007801200440038811056e0acc00580150116025434187030e6a034404280830e6209dc05f802b037a1cbc03d86ed00ea006200ac00710220adc0058009002219ec390871d011a1bcc0688083017e00ac05381a100f61c5c372800f0029002e00382b71022002441e800b002e022c33a86df00ea049a00bc00710220adc00580090cf61b9403a811a8017001c15b8752800f0024008800b03060d4400b80070116025438180d1010a020c398827707be01bc03e8018800f002400b80110016060c1a8867b0e42023437980d1010a020c38d827707be01bc03e81150dca003c33d871d017e0bc406a80c50d561c5c00381a101e21c6200bc0110016060c1a8881300120a3c1f38069031201bc03e808b0cea1b7c00781128017002400880a900de01f415c800b002e022c04a870301a20214041873104ee006634186ed001e00fc39a80bf025a1cac0d0872f00260014203801f0782006435940178012002c390808d0de602a404282c701a219ec008807d0dca003c037871d05e2031438b81a1034a06d405382270e3e0974334830b0cd5002e00480a9107a01a4045867500220244054807d107a1b7c007806f0016005c1e08401037210940cb87010512076438280c70df901a6004883d002201f4037867b0dca1bcc04b806900af003c0058017077a0f041ec840100ae098c12c412d884a0a24418874282270b7c0db83bb02260ca4382412785ba16ac0ab88628237002416e81b90b56049c12f871f047a1702053c71b037a1c62015c0a70055044e38b808b0de902460db86f480d306dc38b400980d2004403e806f012602440044069802201a4089883d110a02141378267058e0d2410f82ba822700440348093011202443b888111026060c1328351085901a60498091002201a4037807d0013044c068883d0f521a643d6874f0012003c00b83bd07820ee420080130f4e06840cc87a28227024c04480910ee205c434687450012044a034c093012202a403480d1107a1ea434c87ad108600ac0de87a703421e8c146801a80d30bbc049808901221dc40b8868d001201e403487450227003c00b83bd077203d43b381a10ed206cc009876a81eb01e417a406980d21da40d980f10ed501ee07a83d48023044c03d8011107a1c8433d80d10e36046c38e82f1006a068c0d287190e2e002c0784113802201ec08d883d01261a6401a81a3034a1e9c19087a280570d0c2dd4011822601ec33d86f3011a1c8408d871d006a068c38c801103661c6c0de802b034a1c5a015c00b002e00ac1de411380f6022408d868d006a068c0d28767051a21ac3b4407b80f605f40458091025a0254381811302ee0adc37d803503461bdc0d986f9037a18ec04f865c80f70244045812d02fa044c0bb867500f6049c431814b026e16d2096c83d025904c6323809f0ccd04b604a8113012204c4442812d01060214137807f007e001403680b3017d04c603d8682825b044c0bb817d01520ccc43141138226) (q (ReplayFast.packedGroup 5 0x1de1f0803280eb1a74067869080e71b3407187c280db01d4038867e80d702240f04069868207540f4875b00e61cea01ec03d0535012e216829f034d00de035804b006e07ac0344037809600dc3e8406b885e01ac3ea81d5100900f601e82c080d3076c3e2405d8f32077c3ce405780ae0172031c31304b501762cb81070b0d01663a0873d03b61ce202bc111020a17ea029c2f30689004e3bb87bf0eaa004c3dc404d82521ca2024c7c3019e1e2a022c72d0e52075c393402381020322008c01101e607bc01140418756011201fc3dd05f500f606580df0e1500ee13880ee806f0764401402d800e0122013c77b0fc21d743fc80130fdd002e00583b28047077403487ca803f1c440ca8798802f09dc163801907250046410803f082203ca004c0230022005c01880a5000a007c01380088047004400b802310c2001c15a8874802f001c00b801110c2162c01182b3021e165a011c0110046029415782ab006200a403f80b1003e01b4013c2d501b603ea011c0170566001c2cb801107fe0c042c98591040e15540ae858e8023004403e87530023008c0088007060a005c2aa881102c2162409d803b0b2e00dc003801707fe164c357858e80230adc01182a90566005c003847f024601240084023802e001c01183050b32001c18280170076165c08b85870aaa0c9c003801707fe164c0e4858e80470adc1598017000e1664091858b0b2e001c00b847f07fe164c0298591041e008a008c3a700220be200bc06f0ea6005c43082b3000e009c02680eb00b200c409580f6804f017433c80750dc5005e037875300de00f407082b3000e0ffc15682a9008206940168063000a005c1c280db05f203fc1d3816b016602dc2d580830c12026416581b10356009c02b856f0466187200bc2f705aa039c00b830301fd01061598007017601040118042807b00f400380770092087a01ec83d051e0b34159800707fe0aa403b881102760b7416a8169024a025401e84bf097612cc048845e80ef0acc037812280bb01c403c80770d09015e30680a10bcd01161ae83928087010c022862d040a1892022c0450406189a021c62100861872027c04f02d501360868613021217ea022c2090087081c30c403985861ada013c74d0f421c7c07a8696803b04e40b44013857e00740de818b0025006614e833880230b4c16c80af00f5002607d800907120e4418d400b8b4e035c06c86d68013005c07d4007800e002c02b804d02f6215c013800901160f9a004c0110016013402b811700ce215c01383df010a0234022800702f610ec02e81ad001206ec14981a1034a0aec0978015812e1bfa004c05710ae) (ReplayFast.packedGroup 4 0xb4009806b039e0104004801300d60744002802b02d2008a009c379012100460058046801f165c2c785550106164a005c201001201bc0d2800f014a00c4214807f018a102c07d805b07de0c8c1c4838d0722022410982b100f6001c02f80c30182013c0b5883d04860c1c11580110016021c308856b0b361832005c0810016180c18980568023001c1bc801f010e182a007c0090402040408e81a5005e046403e81a30426001c04e82b1041e01bc0128009001e021441e8277002e018c1db8243039e00e2007c08f03a2014c0f086b70022003400781b100e6025c009408f809e008a012c831011e20ec17f8024813b0de400fc01f0c1605442b64087821e21bc3174063810e1b9a02fc62d0c1e017c2b840578cbe070433340518b26163c2aa85970b220d8402b805100c5026e185862a8073078401c8052807f0dc401f829681331a8433f80cf0d250136026801b0115025e1458174812b1e4c40480cf0e79011e0048046812301b4048407187fa19f403886868127001c02140918eb21ba407186b8811b001c2fa86210c460f8c300401f8c16203c30e400b8016207c00f408b8d4a1a54067868081130d2c418402b83a200aa00bc2c5002d020e104815c80bb07a40f1401f803e01743cf40818e2a00343cd4079865e07ea024c0490e49))) (q (ReplayFast.packedGroup 3 0x332000c005034e04040048033016a00a4000802100ee01e420483e9071220c406282610006012c1ef80850016001c1b0837900e201a405d400b867a003c03680648007001401981a7016a00a4000807707120984010840907d201e4418842900de04741588003057a00340b5803d017e002c0dc80370119003615e8005006600a401082d700c6004c005c0630012013400383790676002c02a800d00e9004e024801b0131004600a8050801701740224005842e001400580090022110c0c2817d070e00c421483df010a0072002c02f0202002c00480070022045c03381a500760f7c1ed8213041e20c400c8085001e) (q (ReplayFast.packedGroup 2 0x1c08f8046800f0aec1ef8845010a004404980ba800700140198029004207e40da825d036e06bc080800900de0474090807d000620c4069827705fa00fc0428135000e010c04e8027013601843d582f10f65000e00281f904ba000c004800700860de40458095027a016404d809705e2202a001c0070086) (ReplayFast.packedGroup 1 0x28035000206841498005001206bc0db81b5006610a4014825d0042088c0fc80030ea6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12726 : (runProg 6 (evenMask 217) (s12726,get4 s12726 0) p12726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u77 := (R u79 (R u71 Z748 71) 79)
  have u75 := (R u79 (R u71 Z751 71) 79)
  have u95 := (R u79 (R u71 Z754 71) 79)
  have u111 := (R u79 (R u71 Z755 71) 79)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u7 := (R u71 Z300 71)
  have u67 := (R u79 (R u72 (R u71 Z331 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u103 := (R u79 (R u72 (R u71 Z335 71) 72) 79)
  have good : Claims4 f s12726 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z7835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z2242,Z3641,(R (R Z5356 u86 86) u106 106)⟩,⟨Z1025,(R u113 Z2540 113),(R Z4194 u87 87),(R (R Z6759 u68 68) u82 82)⟩,⟨Z1394,(R u113 Z2947 113),Z4496,(R Z7198 u82 82)⟩,⟨(R (R Z1655 u80 80) u95 95),(R u63 Z3238 63),(R Z5145 u78 78),Z7567⟩⟩,⟨⟨(R u65 Z441 65),(R Z2342 u111 111),Z3759,(R (R Z5401 u86 86) u106 106)⟩,⟨(R u24 Z1187 24),(R u116 (R u113 Z2624 113) 116),(R Z4266 u86 86),(R (R Z6868 u68 68) u104 104)⟩,⟨(R u76 Z1440 76),(R (R Z3017 u90 90) u106 106),(R (R Z4624 u103 103) u106 106),(R Z7246 u82 82)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R u63 Z3271 63),(R Z5216 u87 87),Z7693⟩⟩,⟨⟨(R Z695 u6 6),(R u102 Z2376 102),Z3866,(R Z5459 u87 87)⟩,⟨(R u26 Z1289 26),(R u113 Z2727 113),(R Z4318 u87 87),Z7081⟩,⟨Z1503,(R Z3095 u52 52),Z4692,(R Z7286 u82 82)⟩,⟨Z2038,Z3359,Z5264,(R Z7748 u104 104)⟩⟩,⟨⟨Z887,(R (R (R Z2505 u80 80) u104 104) u111 111),(R (R Z4128 u78 78) u86 86),(R Z5735 u106 106)⟩,⟨(R u26 Z1307 26),Z2806,(R Z4364 u87 87),(R Z7175 u82 82)⟩,⟨Z1530,(R u127 Z3163 127),(R Z5070 u78 78),Z7411⟩,⟨Z2145,Z3572,(R (R Z5314 u86 86) u87 87),Z7787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7845,(R u1 Z38 1),(R u1 Z38 1)⟩,Z2254,Z3661,(R Z5362 u86 86)⟩,⟨(R u24 Z1077 24),(R u49 Z2549 49),Z4234,(R (R Z6772 u68 68) u104 104)⟩,⟨Z1399,Z2961,Z4512,(R Z7216 u82 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 Z3249 127),(R Z5196 u86 86),Z7587⟩⟩,⟨⟨(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R (R Z2347 u77 77) u111 111),Z3763,(R Z5411 u86 86)⟩,⟨(R u24 Z1195 24),(R u116 (R u100 Z2679 100) 116),(R (R Z4288 u86 86) u106 106),(R Z7040 u82 82)⟩,⟨Z1468,(R u63 Z3037 63),(R Z4644 u103 103),(R Z7252 u82 82)⟩,⟨(R Z1894 u38 38),(R u127 Z3293 127),(R Z5220 u87 87),Z7710⟩⟩,⟨⟨(R u15 Z727 15),(R u63 (R u15 Z2411 15) 63),Z3875,(R Z5463 u87 87)⟩,⟨(R u26 Z1294 26),(R u113 Z2745 113),(R Z4328 u87 87),Z7127⟩,⟨(R u26 Z1507 26),(R u116 Z3106 116),Z4708,Z7321⟩,⟨Z2121,Z3456,(R (R Z5285 u103 103) u106 106),Z7757⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R u113 Z2527 113),(R Z4144 u78 78),(R (R Z5820 u103 103) u106 106)⟩,⟨(R u26 Z1311 26),(R u127 Z2834 127),(R Z4440 u103 103),(R (R Z7181 u82 82) u104 104)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z3200,(R (R Z5076 u78 78) u86 86),Z7435⟩,⟨Z2150,Z3579,(R (R Z5323 u86 86) u87 87),Z7803⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u76 Z2278 76),Z3718,(R Z5370 u86 86)⟩,⟨(R u24 Z1087 24),(R u116 (R u113 Z2569 113) 116),Z4242,(R Z6808 u68 68)⟩,⟨(R u26 Z1409 26),Z2979,Z4536,(R (R Z7231 u82 82) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 Z3257 127),(R Z5202 u86 86),(R Z7617 u104 104)⟩⟩,⟨⟨(R (R u76 (R (R Z612 u68 68) u75 75) 76) u80 80),Z2352,Z3830,(R Z5417 u86 86)⟩,⟨(R u26 Z1236 26),(R u116 (R u100 Z2689 100) 116),(R Z4296 u86 86),(R Z7047 u82 82)⟩,⟨(R (R Z1494 u77 77) u95 95),(R u127 Z3057 127),(R Z4660 u106 106),(R Z7270 u82 82)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R u127 Z3297 127),Z5244,Z7722⟩⟩,⟨⟨(R u15 Z762 15),Z2454,Z3880,(R Z5495 u87 87)⟩,⟨(R u26 Z1298 26),(R Z2776 u38 38),(R Z4346 u87 87),Z7133⟩,⟨(R u26 Z1512 26),(R u116 Z3115 116),Z4724,Z7352⟩,⟨(R Z2133 u106 106),Z3489,(R Z5295 u106 106),Z7762⟩⟩,⟨⟨(R u24 Z971 24),(R u113 Z2531 113),(R (R Z4164 u78 78) u106 106),(R Z6742 u68 68)⟩,⟨Z1364,(R u24 Z2875 24),Z4458,(R Z7190 u82 82)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3216,(R (R Z5084 u78 78) u86 86),Z7442⟩,⟨Z2156,Z3613,(R Z5340 u86 86),Z7811⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z2300,Z3735,(R (R Z5397 u86 86) u106 106)⟩,⟨(R u24 Z1133 24),(R u49 Z2610 49),(R (R Z4254 u86 86) u87 87),(R Z6837 u68 68)⟩,⟨(R u76 Z1428 76),(R Z3013 u90 90),Z4544,(R Z7239 u82 82)⟩,⟨(R (R Z1735 u36 36) u38 38),(R u63 Z3267 63),(R Z5207 u86 86),(R Z7645 u104 104)⟩⟩,⟨⟨(R u15 Z622 15),Z2360,Z3860,(R Z5440 u87 87)⟩,⟨Z1280,(R u116 (R u100 Z2693 100) 116),(R Z4304 u86 86),(R Z7061 u104 104)⟩,⟨(R (R Z1499 u77 77) u95 95),Z3068,Z4676,(R Z7278 u82 82)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z3318,Z5256,Z7740⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z2478,Z3886,Z5658⟩,⟨(R u26 Z1303 26),Z2790,(R Z4356 u87 87),Z7159⟩,⟨Z1516,(R u127 Z3151 127),(R Z5060 u78 78),(R Z7382 u104 104)⟩,⟨Z2141,Z3498,Z5307,(R Z7781 u104 104)⟩⟩,⟨⟨(R u24 Z982 24),(R u113 Z2535 113),(R Z4178 u78 78),(R (R Z6752 u68 68) u82 82)⟩,⟨(R Z1389 u95 95),(R (R Z2909 u88 88) u104 104),(R Z4484 u103 103),(R Z7194 u82 82)⟩,⟨Z1629,Z3227,(R (R Z5089 u78 78) u87 87),(R Z7472 u104 104)⟩,⟨(R (R Z2237 u75 75) u111 111),Z3619,(R Z5349 u86 86),(R Z7823 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z7836,(R u65 Z32 65),(R u65 Z32 65)⟩,Z2243,Z3642,(R Z5358 u86 86)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R u49 Z2546 49),Z4210,(R (R Z6762 u68 68) u82 82)⟩,⟨(R u26 Z1395 26),(R u113 Z2953 113),Z4500,(R Z7200 u82 82)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R u63 Z3240 63),(R Z5184 u78 78),Z7576⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2343 u77 77) u111 111),Z3760,(R (R Z5402 u86 86) u106 106)⟩,⟨(R u24 Z1189 24),(R u113 Z2633 113),(R Z4270 u86 86),(R Z6873 u68 68)⟩,⟨(R Z1442 u90 90),Z3018,(R Z4628 u103 103),(R Z7247 u82 82)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R u63 Z3272 63),(R Z5217 u87 87),Z7695⟩⟩,⟨⟨(R Z696 u6 6),(R u102 Z2382 102),Z3868,(R Z5460 u87 87)⟩,⟨(R u26 Z1290 26),(R u113 Z2733 113),(R Z4322 u87 87),Z7096⟩,⟨Z1504,(R Z3096 u52 52),Z4696,(R Z7292 u82 82)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),Z3451,Z5265,(R Z7753 u104 104)⟩⟩,⟨⟨Z922,(R u49 Z2509 49),(R (R Z4130 u78 78) u87 87),Z5744⟩,⟨(R u26 Z1308 26),(R u63 Z2814 63),(R Z4366 u87 87),(R Z7176 u82 82)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R u127 Z3166 127),(R Z5071 u78 78),Z7412⟩,⟨Z2146,Z3574,(R (R Z5316 u86 86) u87 87),Z7790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7848,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u76 Z2275 76),Z3663,(R (R Z5366 u86 86) u106 106)⟩,⟨(R u24 Z1078 24),(R u49 Z2550 49),Z4236,(R Z6774 u68 68)⟩,⟨Z1401,Z2965,(R Z4524 u103 103),(R (R Z7220 u82 82) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z3250 127),(R Z5197 u86 86),(R Z7590 u104 104)⟩⟩,⟨⟨(R u15 Z530 15),Z2348,Z3764,(R Z5412 u86 86)⟩,⟨(R u24 Z1197 24),(R u116 Z2680 116),(R Z4290 u86 86),(R Z7042 u82 82)⟩,⟨Z1470,(R u127 Z3050 127),(R Z4648 u103 103),(R Z7255 u82 82)⟩,⟨(R u102 Z1905 102),(R u127 Z3294 127),(R Z5221 u87 87),(R Z7713 u104 104)⟩⟩,⟨⟨(R u15 Z731 15),(R u63 (R u15 Z2417 15) 63),Z3876,(R (R Z5488 u87 87) u106 106)⟩,⟨(R u26 Z1295 26),Z2750,(R (R Z4340 u87 87) u103 103),Z7128⟩,⟨Z1508,(R u116 Z3111 116),Z4712,Z7331⟩,⟨Z2125,Z3458,(R Z5292 u106 106),Z7758⟩⟩,⟨⟨(R Z967 u67 67),(R u113 Z2528 113),(R Z4146 u78 78),(R Z5832 u103 103)⟩,⟨Z1341,(R u127 Z2837 127),(R Z4444 u106 106),(R Z7183 u82 82)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),Z3201,(R (R Z5077 u78 78) u86 86),Z7436⟩,⟨Z2153,Z3589,(R (R Z5324 u86 86) u87 87),Z7804⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u100 (R u76 Z2286 76) 100),Z3719,(R Z5371 u86 86)⟩,⟨(R u24 Z1089 24),(R u116 (R u113 Z2570 113) 116),Z4246,(R (R Z6811 u68 68) u104 104)⟩,⟨Z1412,(R u26 Z2981 26),Z4538,(R Z7236 u82 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z5204 u86 86),Z7623⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u75 75) 76) u80 80),Z2354,Z3854,(R (R Z5436 u87 87) u106 106)⟩,⟨Z1273,(R u116 (R u100 Z2690 100) 116),(R Z4298 u86 86),(R Z7051 u82 82)⟩,⟨(R Z1495 u95 95),(R u127 Z3061 127),(R Z4664 u106 106),(R (R Z7273 u82 82) u104 104)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R u127 Z3298 127),Z5245,Z7725⟩⟩,⟨⟨(R u15 Z768 15),Z2475,Z3881,(R Z5503 u87 87)⟩,⟨(R u26 Z1299 26),Z2781,(R Z4350 u87 87),Z7136⟩,⟨(R u26 Z1513 26),(R u63 Z3127 63),Z4732,Z7356⟩,⟨Z2137,Z3491,(R Z5296 u106 106),Z7764⟩⟩,⟨⟨Z973,(R u113 Z2532 113),(R Z4168 u78 78),(R Z6747 u68 68)⟩,⟨Z1366,(R Z2880 u52 52),Z4468,(R Z7191 u82 82)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3219,(R (R Z5085 u78 78) u86 86),Z7443⟩,⟨Z2210,Z3615,(R Z5341 u86 86),Z7814⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z2317,Z3739,(R (R Z5398 u86 86) u106 106)⟩,⟨(R u24 Z1183 24),(R u116 (R u113 Z2621 113) 116),(R (R Z4256 u86 86) u87 87),(R Z6842 u68 68)⟩,⟨(R u76 Z1430 76),(R (R Z3014 u90 90) u106 106),Z4548,(R Z7240 u82 82)⟩,⟨Z1783,(R u63 Z3268 63),(R Z5211 u87 87),Z7651⟩⟩,⟨⟨(R u15 Z634 15),Z2361,Z3861,(R (R Z5456 u87 87) u103 103)⟩,⟨(R Z1283 u90 90),(R u116 Z2695 116),(R Z4306 u86 86),Z7062⟩,⟨Z1500,(R Z3092 u52 52),Z4680,(R Z7282 u82 82)⟩,⟨(R (R u102 Z1971 102) u104 104),Z3320,(R Z5260 u103 103),Z7743⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z2479,(R Z4122 u78 78),Z5659⟩,⟨(R u26 Z1304 26),(R u102 Z2791 102),(R Z4358 u87 87),Z7162⟩,⟨(R u26 Z1518 26),(R u127 Z3152 127),(R Z5061 u78 78),Z7387⟩,⟨Z2142,Z3563,Z5308,Z7782⟩⟩,⟨⟨(R u24 Z987 24),(R u113 Z2536 113),(R Z4184 u78 78),(R (R Z6753 u68 68) u82 82)⟩,⟨(R (R Z1390 u75 75) u95 95),(R u113 Z2940 113),(R Z4486 u106 106),(R (R Z7195 u82 82) u104 104)⟩,⟨Z1645,(R u63 Z3232 63),(R (R Z5091 u78 78) u87 87),Z7479⟩,⟨(R (R Z2238 u75 75) u111 111),Z3620,(R Z5350 u86 86),(R Z7826 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z7839,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z2245,Z3644,(R Z5359 u86 86)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R u49 Z2547 49),(R Z4226 u106 106),(R Z6767 u68 68)⟩,⟨(R u26 Z1396 26),(R u113 Z2956 113),Z4508,(R Z7201 u82 82)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R u63 Z3247 63),(R (R Z5193 u86 86) u87 87),Z7577⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R (R Z2344 u77 77) u111 111),Z3761,(R Z5404 u86 86)⟩,⟨(R u24 Z1191 24),(R u113 Z2635 113),(R Z4272 u86 86),(R Z6877 u68 68)⟩,⟨Z1447,(R u63 Z3024 63),(R Z4632 u103 103),(R (R Z7250 u82 82) u104 104)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R u63 Z3274 63),(R Z5218 u87 87),Z7696⟩⟩,⟨⟨(R Z697 u6 6),(R u102 Z2388 102),Z3873,(R Z5461 u87 87)⟩,⟨(R u26 Z1292 26),(R u113 Z2739 113),(R Z4324 u87 87),Z7106⟩,⟨(R u26 Z1505 26),(R Z3097 u52 52),Z4700,Z7296⟩,⟨Z2083,Z3452,Z5266,Z7754⟩⟩,⟨⟨Z940,(R u113 Z2525 113),(R Z4140 u78 78),Z5747⟩,⟨(R u26 Z1309 26),(R u63 Z2815 63),Z4424,(R Z7177 u82 82)⟩,⟨(R (R Z1549 u78 78) u90 90),Z3186,(R (R (R Z5073 u78 78) u86 86) u87 87),Z7423⟩,⟨Z2147,Z3575,(R (R (R Z5320 u86 86) u87 87) u106 106),Z7793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7851,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u100 Z2276 100),Z3696,(R Z5368 u86 86)⟩,⟨(R u24 Z1080 24),(R u49 Z2551 49),Z4238,(R Z6782 u68 68)⟩,⟨Z1403,Z2977,(R Z4528 u106 106),(R Z7226 u82 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u127 Z3253 127),(R (R Z5200 u86 86) u103 103),Z7592⟩⟩,⟨⟨(R u15 Z531 15),Z2349,Z3813,(R Z5413 u86 86)⟩,⟨(R u24 Z1200 24),(R u116 (R u100 Z2685 100) 116),(R Z4292 u86 86),(R Z7043 u82 82)⟩,⟨Z1471,(R u127 Z3051 127),(R Z4652 u106 106),(R Z7256 u82 82)⟩,⟨(R (R Z1923 u69 69) u103 103),(R u127 Z3295 127),Z5241,(R Z7716 u104 104)⟩⟩,⟨⟨(R u15 (R Z741 u7 7) 15),(R u63 (R u15 Z2420 15) 63),Z3878,(R (R Z5490 u87 87) u106 106)⟩,⟨(R u26 Z1296 26),Z2753,(R (R Z4342 u87 87) u106 106),(R Z7130 u104 104)⟩,⟨Z1510,(R u116 Z3112 116),Z4716,Z7349⟩,⟨Z2128,Z3460,(R Z5293 u106 106),Z7759⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R u113 Z2529 113),(R Z4148 u78 78),Z5858⟩,⟨Z1355,(R (R Z2855 u87 87) u103 103),Z4452,(R Z7186 u82 82)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3212,(R (R (R Z5081 u78 78) u86 86) u106 106),(R Z7437 u104 104)⟩,⟨Z2154,Z3591,(R (R Z5325 u86 86) u87 87),Z7807⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R u76 Z2287 76),Z3722,(R Z5372 u86 86)⟩,⟨(R u24 Z1091 24),(R u113 Z2572 113),Z4248,(R Z6813 u68 68)⟩,⟨Z1425,(R u26 Z2984 26),Z4540,(R Z7237 u82 82)⟩,⟨(R (R Z1733 u36 36) u38 38),(R u63 Z3265 63),(R Z5205 u86 86),Z7641⟩⟩,⟨⟨(R (R u76 (R (R Z616 u68 68) u75 75) 76) u80 80),Z2355,Z3858,(R Z5437 u87 87)⟩,⟨Z1274,(R u116 Z2691 116),(R Z4300 u86 86),(R Z7052 u82 82)⟩,⟨(R (R Z1496 u77 77) u95 95),(R u127 Z3062 127),(R Z4668 u106 106),(R (R Z7276 u82 82) u104 104)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R u127 Z3299 127),Z5247,Z7736⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z2476,Z3882,(R Z5506 u87 87)⟩,⟨(R u26 Z1301 26),(R u102 Z2782 102),(R Z4352 u87 87),Z7144⟩,⟨Z1514,(R u63 Z3128 63),(R (R Z5057 u78 78) u86 86),Z7361⟩,⟨Z2138,Z3495,Z5299,Z7765⟩⟩,⟨⟨(R u24 Z976 24),(R u113 Z2533 113),(R Z4172 u78 78),(R (R Z6749 u68 68) u82 82)⟩,⟨Z1369,(R u116 Z2886 116),Z4470,(R Z7192 u82 82)⟩,⟨Z1606,Z3221,(R (R Z5086 u78 78) u86 86),Z7451⟩,⟨Z2212,Z3616,(R (R Z5345 u86 86) u106 106),(R Z7821 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2318,Z3756,(R (R Z5399 u86 86) u106 106)⟩,⟨(R u24 Z1184 24),(R u116 (R u113 Z2622 113) 116),(R Z4262 u86 86),(R Z6847 u68 68)⟩,⟨(R u76 Z1437 76),(R (R Z3015 u90 90) u106 106),Z4550,(R (R Z7241 u82 82) u104 104)⟩,⟨(R Z1788 u36 36),(R u63 Z3269 63),(R (R Z5214 u87 87) u103 103),(R Z7667 u104 104)⟩⟩,⟨⟨(R Z693 u6 6),Z2364,Z3863,(R (R Z5457 u87 87) u106 106)⟩,⟨(R Z1285 u90 90),Z2700,(R Z4308 u86 86),Z7067⟩,⟨(R u26 Z1501 26),(R Z3093 u52 52),Z4684,(R Z7283 u82 82)⟩,⟨Z1978,Z3351,(R Z5261 u106 106),Z7744⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z2502 u80 80) u104 104) u111 111),(R Z4124 u78 78),(R Z5729 u103 103)⟩,⟨(R u26 Z1305 26),(R u102 Z2793 102),(R Z4360 u87 87),Z7169⟩,⟨(R u26 Z1519 26),(R u127 Z3153 127),(R Z5062 u78 78),Z7388⟩,⟨Z2143,Z3564,Z5310,Z7783⟩⟩,⟨⟨(R u116 Z1005 116),(R u113 Z2537 113),(R Z4188 u78 78),(R (R Z6754 u68 68) u82 82)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u113 Z2943 113),(R Z4488 u106 106),(R Z7196 u82 82)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R u63 Z3233 63),(R (R Z5096 u78 78) u87 87),Z7481⟩,⟨(R (R Z2240 u75 75) u111 111),Z3633,(R Z5351 u86 86),(R Z7829 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z7842,(R u1 Z37 1),(R u1 Z37 1)⟩,Z2248,Z3651,(R Z5361 u86 86)⟩,⟨(R (R Z1075 u69 69) u87 87),(R u49 Z2548 49),(R Z4228 u106 106),(R Z6769 u68 68)⟩,⟨(R u26 Z1398 26),(R u113 Z2958 113),Z4510,(R Z7215 u82 82)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z3248 127),(R Z5195 u86 86),(R Z7581 u104 104)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z2345 u77 77) u111 111),Z3762,(R Z5406 u86 86)⟩,⟨(R u24 Z1193 24),(R u113 Z2636 113),(R (R Z4286 u86 86) u106 106),(R Z7038 u82 82)⟩,⟨Z1465,(R u63 Z3025 63),(R Z4636 u103 103),(R Z7251 u82 82)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R u127 Z3292 127),(R Z5219 u87 87),Z7703⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z2397 u78 78) u106 106),Z3874,(R Z5462 u87 87)⟩,⟨(R u26 Z1293 26),(R u113 Z2744 113),(R Z4326 u87 87),(R Z7111 u104 104)⟩,⟨(R u26 Z1506 26),(R u116 Z3105 116),Z4704,Z7305⟩,⟨Z2084,Z3454,Z5267,Z7755⟩⟩,⟨⟨(R Z965 u87 87),(R u113 Z2526 113),(R Z4142 u78 78),Z5750⟩,⟨(R u26 Z1310 26),(R u63 Z2826 63),Z4428,(R Z7178 u82 82)⟩,⟨(R (R Z1550 u78 78) u86 86),Z3198,(R (R Z5075 u78 78) u86 86),Z7434⟩,⟨Z2148,Z3578,(R (R Z5322 u86 86) u87 87),(R Z7802 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u100 (R u76 Z2277 76) 100),Z3716,(R Z5369 u86 86)⟩,⟨Z1083,(R u116 (R u113 Z2568 113) 116),Z4240,(R Z6791 u68 68)⟩,⟨(R u26 Z1407 26),(R u26 Z2978 26),Z4532,(R Z7227 u82 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u127 Z3254 127),(R (R Z5201 u86 86) u106 106),(R Z7613 u104 104)⟩⟩,⟨⟨(R u76 Z607 76),Z2351,Z3829,(R Z5415 u86 86)⟩,⟨Z1235,(R u116 Z2686 116),(R Z4294 u86 86),(R (R Z7046 u82 82) u104 104)⟩,⟨Z1482,(R u127 Z3056 127),(R Z4656 u106 106),(R Z7263 u82 82)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R u127 Z3296 127),Z5243,(R Z7717 u104 104)⟩⟩,⟨⟨(R u15 Z761 15),(R u63 (R u15 Z2421 15) 63),Z3879,(R (R Z5491 u87 87) u106 106)⟩,⟨(R u26 Z1297 26),Z2768,(R (R Z4344 u87 87) u106 106),Z7131⟩,⟨(R u26 Z1511 26),(R u116 Z3114 116),Z4720,Z7351⟩,⟨(R Z2130 u106 106),Z3465,(R Z5294 u106 106),Z7761⟩⟩,⟨⟨Z970,(R u113 Z2530 113),(R (R Z4160 u78 78) u103 103),(R Z6738 u68 68)⟩,⟨Z1363,Z2859,Z4456,(R Z7187 u82 82)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3213,(R (R Z5083 u78 78) u86 86),Z7440⟩,⟨Z2155,Z3596,(R (R Z5326 u86 86) u87 87),Z7808⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R u100 (R u76 Z2288 76) 100),Z3733,(R (R (R Z5390 u86 86) u103 103) u106 106)⟩,⟨(R u24 Z1130 24),(R u113 Z2575 113),Z4250,(R Z6835 u68 68)⟩,⟨(R u76 Z1426 76),(R Z3012 u106 106),Z4542,(R Z7238 u82 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R u63 Z3266 63),(R Z5206 u86 86),Z7642⟩⟩,⟨⟨(R u15 Z621 15),Z2358,Z3859,(R Z5439 u87 87)⟩,⟨Z1277,(R u116 (R u100 Z2692 100) 116),(R Z4302 u86 86),Z7058⟩,⟨(R (R Z1497 u77 77) u95 95),(R u127 Z3063 127),(R Z4672 u106 106),(R (R Z7277 u82 82) u104 104)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z3316,Z5254,Z7737⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z2477,Z3885,(R Z5656 u106 106)⟩,⟨(R u26 Z1302 26),(R u102 Z2787 102),(R Z4354 u87 87),(R Z7157 u104 104)⟩,⟨Z1515,(R u63 Z3140 63),(R (R Z5058 u78 78) u87 87),Z7365⟩,⟨Z2139,Z3496,Z5301,Z7768⟩⟩,⟨⟨(R u24 Z981 24),(R u113 Z2534 113),(R Z4176 u78 78),(R (R Z6751 u68 68) u82 82)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u116 Z2896 116),Z4472,(R Z7193 u82 82)⟩,⟨(R u24 Z1617 24),Z3224,(R (R Z5087 u78 78) u86 86),Z7452⟩,⟨(R Z2236 u111 111),Z3618,(R Z5348 u86 86),(R Z7822 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z2319,Z3758,(R (R Z5400 u86 86) u106 106)⟩,⟨(R u24 Z1186 24),(R u116 (R u113 Z2623 113) 116),(R Z4264 u86 86),(R (R Z6863 u68 68) u104 104)⟩,⟨(R u76 Z1439 76),(R (R Z3016 u90 90) u106 106),Z4552,(R Z7244 u82 82)⟩,⟨(R (R Z1817 u67 67) u103 103),(R u63 Z3270 63),(R (R Z5215 u87 87) u106 106),(R Z7672 u104 104)⟩⟩,⟨⟨Z694,Z2367,Z3864,(R Z5458 u87 87)⟩,⟨(R Z1286 u90 90),(R u49 Z2719 49),(R Z4310 u86 86),Z7080⟩,⟨Z1502,Z3094,Z4688,(R Z7285 u82 82)⟩,⟨Z1989,Z3352,Z5262,Z7747⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z2504 u80 80) u104 104) u111 111),(R (R Z4126 u78 78) u86 86),(R Z5730 u103 103)⟩,⟨(R u26 Z1306 26),(R Z2801 u86 86),(R Z4362 u87 87),(R Z7173 u82 82)⟩,⟨Z1520,(R u127 Z3154 127),(R Z5067 u78 78),Z7391⟩,⟨Z2144,Z3566,Z5311,Z7786⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R u113 Z2538 113),(R Z4190 u86 86),(R (R (R Z6757 u68 68) u82 82) u104 104)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u113 Z2946 113),Z4492,(R Z7197 u82 82)⟩,⟨(R (R Z1654 u88 88) u95 95),(R u63 Z3237 63),(R (R Z5099 u78 78) u87 87),Z7488⟩,⟨(R (R Z2241 u75 75) u111 111),Z3639,(R Z5352 u86 86),Z7833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12726 ok12726)
