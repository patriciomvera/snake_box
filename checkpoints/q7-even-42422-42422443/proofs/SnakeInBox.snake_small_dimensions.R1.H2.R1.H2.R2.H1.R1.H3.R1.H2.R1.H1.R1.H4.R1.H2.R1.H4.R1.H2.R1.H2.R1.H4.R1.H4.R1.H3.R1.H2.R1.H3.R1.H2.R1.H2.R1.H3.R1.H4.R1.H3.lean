import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s29267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 57349) (lf 57349)) (node (lf 860217) (lf 810733702350274588) (lf 860217) (lf 860217)) (node (lf 1613965) (lf 1062924286098661384) (lf 1613965) (lf 1613965)) (node (lf 16309182643) (lf 8707610881700160389140) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 107212853379100) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357093109778) (lf 1116987273641623596) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 9076798002144061472918) (lf 1004410480989077554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 972868784883204134) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147925139) (lf 981891933633462330) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 981883681256456244) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 1099000918181838922) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 7969876246530466807864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85835946946058649289785356) (lf 783712100156669968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 138546787287118) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 945830694041911304) (lf 7181262891) (lf 7181262891)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 8043645193033766928412) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 1004418175020449804) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028069) (lf 7969822183543728963604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 981891932693938220) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 819750795330633774) (lf 64325524299827) (lf 64325524299827)) (node (lf 6107586635) (lf 972878680957845560) (lf 6107586635) (lf 6107586635)) (node (lf 16980599019) (lf 828755793951522858) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 1116998271643877440) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 100062001266742) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 5460866824533992112136) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 9003056044246666379320) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 963869282075574288) (lf 1319067) (lf 1319067)) (node (lf 1876165) (lf 1135026961187029076) (lf 1876165) (lf 1876165)) (node (lf 110016824881924623630630956) (lf 666609714691473420) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 963856088607408156) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 1004411578487455764) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 9002902902068126203924) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 1116988376039227438) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025301) (lf 9298276001523035996206) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389353557) (lf 134148203995196) (lf 8389353557) (lf 8389353557)) (node (lf 8389566525) (lf 828760191998033970) (lf 8389566525) (lf 8389566525))) (node (node (lf 12416458889) (lf 119859854393428) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860077) (lf 102261024522298) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 1098993765584617532) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 7516880912) (lf 4362346513) (lf 4362346513)) (node (lf 1777863) (lf 9298276025712291807322) (lf 1777863) (lf 1777863)) (node (lf 7584211023) (lf 6789203536828359393292) (lf 7584211023) (lf 7584211023)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 13087014928) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 7084369473998944649260) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 1004410480183771174) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943320) (lf 8707628905994274553894) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9150449850652492824628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 972886377539240006) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 9002893911361545863218) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 119857707090010) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 1135012667535818816) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 8707908145663846449220) (lf 3424553) (lf 3424553))) (node (node (lf 6912663591) (lf 8043555121041219354652) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 828737104602660872) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 7969876222341210996748) (lf 8255348851) (lf 8255348851)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 819740899725983772) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 666609717040283660) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329415221) (lf 8560054943508725055508) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624369291) (lf 89620667432988) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 963864885774172204) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882133) (lf 1004421476105519154) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 7748515307749944885286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925125) (lf 1135009371618508858) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 98963563479092) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 1062972121699680338) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7969885253729721565240) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 85767544340496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 119853210615886) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1098953083654209544) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 9298023790048298139676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 1044957718492545036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 882786895388966932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 1116987276527599660) (lf 1171471) (lf 1171471)) (node (lf 4094107701) (lf 95663149400110) (lf 4094107701) (lf 4094107701)) (node (lf 6107521051) (lf 1099000916973879352) (lf 6107521051) (lf 6107521051)) (node (lf 16846315707) (lf 8560118005998136262698) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659209) (lf 10939433038) (lf 10134659209) (lf 10134659209)) (node (lf 855786745484361882) (lf 8043744286519220420662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 893029) (lf 630578718649188360) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 972885277557686332) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1135006070465789968) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 136347495825492) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314358828) (lf 6789149493632830849036) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227973))) (node (node (node (lf 882786900221427845) (lf 107212852920336) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129753983303820) (lf 9298140883638609985564) (lf 129753983303820) (lf 129753983303820)) (node (lf 5704933397) (lf 1004421474092253204) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 8707809040083765051412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 878304193998700596) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152566751380) (lf 9150404814656219037748) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510256157) (lf 1004413780731969604) (lf 6510256157) (lf 6510256157)) (node (lf 141304224719085) (lf 7969822200036403380274) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828750302433935496) (lf 10939662420) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311925) (lf 1135009369001033786) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798631) (lf 7231871349203642138632) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 1062977062656868412) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 1117010363385823248) (lf 12953329821) (lf 12953329821)) (node (lf 15637995657) (lf 122605479125012) (lf 15637995657) (lf 15637995657)) (node (lf 16040943791) (lf 828739301277106188) (lf 16040943791) (lf 16040943791)) (lf 3457359))) (node (node (node (lf 1140924423) (lf 774704902311346204) (lf 1140924423) (lf 1140924423)) (node (lf 12886327468) (lf 9150422824656682041388) (lf 12886327468) (lf 12886327468)) (node (lf 65426915254355) (lf 1004421475300212774) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 7231925408891845099558) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 107214598209590) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 98963563331636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 1062958370959122502) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 9003056040948131495986) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 10939662432) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 981890279399964736) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 828737102253850632) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 9002984000946279481426) (lf 3309867) (lf 3309867))) (node (node (lf 127005875298439) (lf 9297933718055750565916) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328513094792527882) (lf 74773166522376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 8707836057283482812428) (lf 7986896947) (lf 7986896947)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 10994736881380184383498) (lf 837755297832845340) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12322920488879339913230) (lf 1004403881369075724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306044981) (lf 801722101559345172) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944059559947) (lf 1135014318951071772) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 9298140892434703007788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549291054346977364) (lf 1099000916571226162) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445854496202495295672) (lf 9002893904764476096550) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3691175955) (lf 105564055699520) (lf 3691175955) (lf 3691175955)) (node (lf 16711622837) (lf 1135006070466281524) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 1062968266563772504) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 8707773031077955321912) (lf 8658034753) (lf 8658034753))) (node (node (lf 87971467526284) (lf 810742494416699408) (lf 87971467526284) (lf 87971467526284)) (node (lf 1663171) (lf 981902372551442516) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 8707745983091911983112) (lf 16846250187) (lf 16846250187)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 3309947) (lf 4630585349) (lf 4630585349)) (node (lf 3020251149) (lf 1134992876326469660) (lf 3020251149) (lf 3020251149)) (node (lf 133605092909203) (lf 1004396185324437524) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980596) (lf 1044916484390223892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 5301739535) (lf 5301739535)) (node (lf 4094074901) (lf 981880382318870574) (lf 4094074901) (lf 4094074901)) (node (lf 1126021967331868874) (lf 122609103093820) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 1044928579018129450) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563860617) (lf 119859854393422) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026805) (lf 864793388674187322) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906709733) (lf 6124985639985762959368) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 909835981346619452) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 105558753935376) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 981902374027870294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 8560036924712169029644) (lf 16980484325) (lf 16980484325)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 105564055535632) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1134992876326748188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973385285) (lf 1062972117538930708) (lf 5973385285) (lf 5973385285)) (node (lf 9150697582724241866934) (lf 9002983966861419020308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 981891933230809140) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 7896044232040197341236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305452923551772) (lf 1004421477313478724) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 140754468946156) (lf 882803388063383602) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 972878685320429704) (lf 136352529055828) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 33538661785629) (lf 963875879145553984) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 7969903274725300846660) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 136347495694352) (lf 1466531) (lf 1466531)) (node (lf 15638143173) (lf 127558314950719) (lf 15638143173) (lf 15638143173)) (node (lf 70926084186217) (lf 8560117989505461846028) (lf 70926084186217) (lf 70926084186217)) (lf 3195219))) (node (node (node (lf 1138699) (lf 878300893853155356) (lf 1138699) (lf 1138699)) (node (lf 1573036) (lf 9150449846254446313516) (lf 1573036) (lf 1573036)) (node (lf 65426915254295) (lf 1004403883382341674) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456441) (lf 9002812839971183280166) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 107214598307894) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 981883680853753908) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 1004418179181199434) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 909828284765143096) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 138549404860512) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1116998268757999680) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 7748461248061741924360) (lf 16712016103) (lf 16712016103)) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 783712104586002460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 891787499385962504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 6567788569145960087572) (lf 16577896691) (lf 16577896691)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 837755300114546716) (lf 102815948431499) (lf 102815948431499)) (node (lf 47834460741651) (lf 891789698409218060) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434528969722038816768052) (lf 828743699323617300) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95118293049483) (lf 94568939372588) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929061901273685835922) (lf 9298276000423524368428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777879) (lf 1004413779926663224) (lf 1777879) (lf 1777879)) (node (lf 8255266875) (lf 9003056034351061729318) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237127) (lf 981891934036115520) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 864791190456238134) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 1062977070374420584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 8560262128882793775160) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 963865983540641808) (lf 221207) (lf 221207)) (node (lf 1459212463387459588) (lf 1135024762163740756) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613)) (lf 3408193))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 59926403964941) (lf 85769423847452) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 122605479100436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 95663149309998) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 1135002771931168814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 127556167467068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 8560172049193664806954) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14563942549) (lf 136350381572174) (lf 14563942549) (lf 14563942549)) (node (lf 33539064504365) (lf 9298023806540972556346) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676933) (lf 7231790284410349322248) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 1044946171204288572) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 1135012667535654928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503777927) (lf 1135024762163822678) (lf 15503777927) (lf 15503777927)) (node (lf 1135037413930598572) (lf 765688906493804556) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 13086916624) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 810742496564248620) (lf 11745419407) (lf 11745419407)) (node (lf 48933972254741) (lf 1004400584578973734) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 6789167522324991524902) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 107214464221236) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 864790090139303988) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1098986069003329604) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1098976173398392882) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 117658683834454) (lf 3959644179) (lf 3959644179)) (node (lf 95509714830349899919687724) (lf 981890277923520576) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 9002956971651933814852) (lf 3227941) (lf 3227941))) (node (node (lf 1315106070263595012) (lf 7084324429206577840156) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1777801) (lf 1004384089891045384) (lf 1777801) (lf 1777801)) (node (lf 1657395039200723052) (lf 972854491232043020) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539287))) (node (node (node (lf 5033517067) (lf 878307490923020316) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 963864884029325356) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215151126) (lf 1062972119015325738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 8560118003799113007142) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981059645083369476) (lf 864793393975787578) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 1135006070466052148) (lf 4362543157) (lf 4362543157)) (node (lf 13060808272824844976194) (lf 1044957722653294666) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2023647) (lf 1062950674377441336) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 138549404860528) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 9298276011418640646208) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795)) (lf 3227955)) (node (node (lf 860199) (lf 810733700068573212) (lf 860199) (lf 860199)) (node (lf 15906463941) (lf 1004418174752014344) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 7453232284685629177876) (lf 16577880275) (lf 16577880275)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 860169) (lf 9150395794262824747036) (lf 860169) (lf 860169)) (node (lf 1941645) (lf 1062972116733624328) (lf 1941645) (lf 1941645)) (node (lf 2007157) (lf 9002758786880050085908) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 963877533110681628) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 1135001672419541036) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1004411580500721714) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 1044926379994873894) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626131) (lf 102265520914490) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 981883682330198068) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 1004421478253002834) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 8560172056890246201400) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 810733698323546128) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 981902372551442510) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261412394) (lf 972852292208787464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 864776896805077020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222141603906) (lf 972854491702034444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028021) (lf 8560117993903508357140) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11610988677) (lf 94568939520044) (lf 11610988677) (lf 11610988677)) (node (lf 3557187605) (lf 9150404811357684154414) (lf 3557187605) (lf 3557187605)) (node (lf 8255135827) (lf 1004421476508172344) (lf 8255135827) (lf 8255135827)) (node (lf 16980599003) (lf 7231952432688632627242) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 100063075008566) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 6124949611188743929864) (lf 860261) (lf 860261)) (node (lf 3187075) (lf 9003074058645175894072) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 98962489376784) (lf 1319063) (lf 1319063)) (node (lf 1613957) (lf 7516979284) (lf 1613957) (lf 1613957)) (node (lf 13429734148749317144620) (lf 7231790286609372577804) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 9150548916650155622428) (lf 11611234445) (lf 11611234445)) (node (lf 48933972369429) (lf 909808494965243924) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 7969903248337021779988) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 1135002774548742190) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101167217918100) (lf 7084369478396991160372) (lf 101167217918100) (lf 101167217918100)) (node (lf 6107602973) (lf 891820484734795844) (lf 6107602973) (lf 6107602973)) (node (lf 8389500989) (lf 7231952437086679138354) (lf 8389500989) (lf 8389500989))) (node (node (lf 14563942537) (lf 10939531348) (lf 14563942537) (lf 14563942537)) (node (lf 68723570860061) (lf 102262098264122) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 6272640657369000624136) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 1044953867785797692) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 136347495596048) (lf 6509830161) (lf 6509830161)) (node (lf 1908935) (lf 136347495825504) (lf 1908935) (lf 1908935)) (node (lf 7584210991) (lf 801717703512834060) (lf 7584210991) (lf 7584210991)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 10939662352) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 7896026213243641315372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1004411579695415334) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 9002776811174164250662) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298023803242437673012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1004421477447696454) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 9002920932959310135346) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 119859854573658) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 8043744292016778559552) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 7453286321284087955464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 9003056050843736145988) (lf 3162411) (lf 3162411))) (node (node (lf 100617059360903) (lf 774704904257503260) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1004403881100640264) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 8560172032700990390284) (lf 7852679251) (lf 7852679251)) (lf 3178845)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 9150404801462079504412) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 1004384090159480844) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 8707628896098669903892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 107212853477404) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 9150548925446248644652) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769431) (lf 1044940128856637490) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 7969876236634862157862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626117) (lf 1135014320964337722) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622839) (lf 1116991671688233012) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 1099000918718709842) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 8707755016679445807160) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971467575444) (lf 963856087935844368) (lf 87971467575444) (lf 87971467575444)) (node (lf 680003) (lf 1135026961187029070) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 7748515291257270468616) (lf 15906726059) (lf 15906726059)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 85767544750108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 1062926485121916940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513076) (lf 891794094777925652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140973579) (lf 1116999921515298860) (lf 1140973579) (lf 1140973579)) (node (lf 3825639445) (lf 963865983540903982) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825607806998102042) (lf 107758515421244) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 8707691958588081111082) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376981) (lf 13086916686) (lf 12416376981) (lf 12416376981)) (node (lf 1126004372998078634) (lf 963870382258569270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 864793387331960848) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 138546787516500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484331) (lf 747674507984289804) (lf 16980484331) (lf 16980484331)) (lf 3260741))) (node (node (node (lf 1105927) (lf 94568939094032) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 85769423945756) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 1044916484390510612) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 864790095440904244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134152768102548) (lf 9297978767246163886132) (lf 134152768102548) (lf 134152768102548)) (node (lf 8389402653) (lf 945863680263340100) (lf 8389402653) (lf 8389402653)) (node (lf 1153060609606975724) (lf 8560118010396182773810) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 972865490509791368) (lf 7516880963) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738221912093) (lf 1135009369001164858) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 7969741112153366380552) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1099005860212703292) (lf 3391773) (lf 3391773))) (node (node (lf 1581217) (lf 1135024762163740688) (lf 1581217) (lf 1581217)) (node (lf 1777861) (lf 122608834625599) (lf 1777861) (lf 1777861)) (node (lf 16040911023) (lf 7231952416195958210572) (lf 16040911023) (lf 16040911023)) (lf 3490127))) (node (node (node (lf 1140924421) (lf 878296495806578716) (lf 1140924421) (lf 1140924421)) (node (lf 1425580) (lf 864785692092792876) (lf 1425580) (lf 1425580)) (node (lf 48934106587159) (lf 1044926379995160614) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554777) (lf 7453286337776762372134) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1116991671688085556) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 1062972120894373958) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 9003074055346641010738) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 13087146080) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9150566950839874437184) (lf 1564859) (lf 1564859)) (node (lf 8121032805) (lf 7231952413996934955016) (lf 8121032805) (lf 8121032805)) (node (lf 3326251) (lf 9003056058540317540434) (lf 3326251) (lf 3326251))) (node (node (lf 819750800901554310) (lf 783712102706954268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 122604673794056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332435) (lf 9002983962463372509196) (lf 8255332435) (lf 8255332435)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 837755298235498524) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 122604942229516) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 7969795161945964691476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 24740957921293) (lf 810742501865848876) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 94565516967980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248486510676) (lf 882806688410271800) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 107215269298240) (lf 5838659603) (lf 5838659603)) (node (lf 16711688377) (lf 9298276004821570879540) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 1062972122102333528) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 7969939296925250109496) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 963864884028997648) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 117654187327572) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 9002893888271801679880) (lf 16846250155) (lf 16846250155)) (lf 3326269))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 7315234859) (lf 963856087936303132) (lf 7315234859) (lf 7315234859)) (node (lf 1089990970954113218) (lf 1004400583371014164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 1062930883168141332) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5301723147) (lf 837765199141748782) (lf 5301723147) (lf 5301723147)) (node (lf 7852236853) (lf 95663954755630) (lf 7852236853) (lf 7852236853)) (node (lf 999919527894007962) (lf 122609640030268) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 1062942977796046890) (lf 2072701) (lf 2072701))) (node (node (lf 14564139159) (lf 10939531342) (lf 14564139159) (lf 14564139159)) (node (lf 35738222026797) (lf 864793389479493690) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443580645) (lf 6567707497755597504520) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 1044943972181000252) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 981890277923356688) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 9298140915524447191126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 8707610877302113878028) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 10939383824) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 9298275991627431346204) (lf 11745452199) (lf 11745452199)) (node (lf 7852466261) (lf 1098983322371915796) (lf 7852466261) (lf 7852466261)) (node (lf 2039929) (lf 8707908119275567382548) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 98966986031156) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 837768493180338228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489042972) (lf 1044942872669577284) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 139105000128748) (lf 972875381952970802) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 972878685320413320) (lf 138551552344148) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723570810925) (lf 105559559356480) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257831) (lf 6789167505832317108232) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 7969939303522319876164) (lf 3490079) (lf 3490079))) (node (node (lf 434221) (lf 6641602571436743295004) (lf 434221) (lf 434221)) (node (lf 14564237449) (lf 630578720997998600) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323242088) (lf 8707691942095406694412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139))) (node (node (node (lf 2885787659) (lf 819744752848519196) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 1004410480452206634) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 828753594928267302) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182836931262867980292) (lf 100066497790006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543159) (lf 98962489638964) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 972888576562495562) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 945857082320977976) (lf 2056415) (lf 2056415))) (node (node (lf 1946378253) (lf 138551552344160) (lf 1946378253) (lf 1946378253)) (node (lf 11806208975238779568160) (lf 1135012667535917120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016101) (lf 7969822176946659196936) (lf 16712016101) (lf 16712016101)) (lf 3506479)) (node (node (lf 8486322024707295297670) (lf 9150368772665060474908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 1004411577682149384) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 6789149498030877360148) (lf 16846332147) (lf 16846332147)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 9150422815860589019164) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026200147) (lf 1004411577950584844) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676543674628493180980) (lf 7231952420594004721684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537246859) (lf 107213927071788) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 810743596075876398) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1004418177973239864) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 801734196187250730) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 105564055797824) (lf 1499287) (lf 1499287)) (node (lf 94902964506261946789871642) (lf 9150449851752004452406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 1099005860212703327) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 8707836081472738623544) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 819754091852234768) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 119853210615892) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 9003056017858387312648) (lf 68727060930667) (lf 68727060930667)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 4094009357) (lf 1116978477548601372) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056095482002) (lf 882786897200971796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 8560172037099036901396) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 981891932828155950) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 963865984212058158) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510305365) (lf 127558314950716) (lf 6510305365) (lf 6510305365)) (node (lf 8658067565) (lf 8707746001783609655338) (lf 8658067565) (lf 8658067565))) (node (node (lf 12416360585) (lf 138551552344142) (lf 12416360585) (lf 12416360585)) (node (lf 33539064504349) (lf 102261024473146) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 7453151213295266594824) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 1062960569982206012) (lf 3375377) (lf 3375377))) (node (node (lf 2214830097) (lf 117653516222480) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 119854284406874) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7969759128750899150860) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 119857706909712) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 8043591158634331406380) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610133) (lf 1004403883113906214) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 765703200144965670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 1135006073083625524) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1099000917779185732) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 7748515314347014651954) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 95509714830349899919622172) (lf 105559559405632) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16577781927) (lf 8707628889501600137224) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 774704903049543708) (lf 1368103) (lf 1368103)) (node (lf 1908873) (lf 1004393985495842824) (lf 1908873) (lf 1908873)) (node (lf 1657395039200723048) (lf 1044912086343712780) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178841))) (node (node (node (lf 9597722763) (lf 89620667285532) (lf 9597722763) (lf 9597722763)) (node (lf 63225878454323) (lf 981879282807242796) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571270) (lf 1004403883919212594) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 8707691956389057855526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371454885892) (lf 102265520767034) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 963869282746941492) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 1062960569982378058) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 1098979471933276216) (lf 2023615) (lf 2023615))) (node (node (lf 1946329101) (lf 1135043456478969976) (lf 1946329101) (lf 1946329101)) (node (lf 11806492703664705568800) (lf 119852807913550) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 882780298319200264) (lf 7315742763) (lf 7315742763)) (lf 3277107)) (node (node (lf 3825524745) (lf 810733700471226396) (lf 3825524745) (lf 3825524745)) (node (lf 13624713357) (lf 972852292678778888) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 7748380189865518874644) (lf 16577880243) (lf 16577880243)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 7046897673) (lf 9297969746852769595420) (lf 7046897673) (lf 7046897673)) (node (lf 15906414733) (lf 1098953083654496264) (lf 15906414733) (lf 15906414733)) (node (lf 66528306159701) (lf 6789167512429386874900) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 981874339434151964) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 8043744281021662281772) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 1004413779524010034) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 1062940778772791334) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 107214866743354) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 9150566944242804670516) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 1044950569250971730) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8707746009480191049784) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 837755296490422288) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 117654187327566) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1044909887320457224) (lf 16040960235) (lf 16040960235)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 864776897878818844) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102157552558725185994768402) (lf 1004421473555382284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205941) (lf 8707691946493453205524) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611119757) (lf 107213927219244) (lf 11611119757) (lf 11611119757)) (node (lf 7852171315) (lf 837765193840148526) (lf 7852171315) (lf 7852171315)) (node (lf 6107586587) (lf 1062950674377728056) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 7453313361573549899818) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1135012667535679552) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 1116992771199762486) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 6272523563778688778248) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 909834881834975292) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 98963563118608) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 136347495694420) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 8559955859918876213260) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 10939293712) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 981870487116922908) (lf 15906218155) (lf 15906218155)) (node (lf 5704933445) (lf 1004413777510744084) (lf 5704933445) (lf 5704933445)) (node (lf 16712130743) (lf 7969939277134040809492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 819754099167117364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152768102578) (lf 819754093865517108) (lf 134152768102578) (lf 134152768102578)) (node (lf 8389353501) (lf 1004411581708681284) (lf 8389353501) (lf 8389353501)) (node (lf 114852675792889672658419772) (lf 7305739413381651562546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14564139169) (lf 6443139139) (lf 14564139169) (lf 14564139169)) (node (lf 35738221977645) (lf 1135009369000935482) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449927751) (lf 6789149491433807593480) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 1062968266563715132) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 138546787287056) (lf 6510092321) (lf 6510092321)) (node (lf 1630345) (lf 1135043453861691488) (lf 1630345) (lf 1630345)) (node (lf 7449960527) (lf 8560090967907697573900) (lf 7449960527) (lf 7449960527)) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 138549404860432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953444525) (lf 9150404810258172526636) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 6789203551122010554406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 100066497511478) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 98961684283444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 1044943972181205062) (lf 6510288929) (lf 6510288929)) (node (lf 2105595) (lf 9002983983354093436978) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1117012567442522202) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 963875879816708160) (lf 516151) (lf 516151)) (node (lf 7584161895) (lf 8560090965708674318344) (lf 7584161895) (lf 7584161895)) (node (lf 3244331) (lf 9003074065242245660740) (lf 3244331) (lf 3244331))) (node (node (lf 127005875364007) (lf 774704905331245084) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 74771019038728) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 9002893890470824935436) (lf 7852679219) (lf 7852679219)) (lf 3244381)))) (node (node (node (node (lf 9518817189505810874372) (lf 3285391) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10994736881380318609451) (lf 9297978754052024352796) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12322848423038629232654) (lf 1004393985764278284) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867061) (lf 9002776801278559600660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 89620667564060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 981879283209945132) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769429) (lf 1044957721042681906) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 8560172046994641551398) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 810733704834072708) (lf 105564055650368) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 1135006070466150452) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 1044953867785855064) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 9002902921859335503928) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971467575436) (lf 85768349646864) (lf 87971467575436) (lf 87971467575436)) (node (lf 1614019) (lf 136347495694414) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 7969876220142187741192) (lf 16040943819) (lf 16040943819)) (lf 3178813))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 963856087936253980) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1098955282677751820) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 909808493555843092) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1140973575) (lf 1135001675037114412) (lf 1140973575) (lf 1140973575)) (node (lf 7852204085) (lf 95663954706478) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855819) (lf 122608700391484) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 882798990016872490) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563860629) (lf 117658683621454) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998078618) (lf 9298122883533751631926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 958565) (lf 8559919828922833928200) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 1062957271447273532) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 102260219002896) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 1135043453861691476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 7231871351402665394188) (lf 139104127639725) (lf 139104127639725)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 98966985670672) (lf 4764803079) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 1116978477548699676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 1044957719029415956) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 8560262109091584475156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 107214463942708) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7084387492795500675124) (lf 1499191) (lf 1499191)) (node (lf 8389304349) (lf 1004418178778546244) (lf 8389304349) (lf 8389304349)) (node (lf 1153060609606975724) (lf 8707691962986127622194) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 972878685320429716) (lf 13087146068) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 1099008059235991612) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 119853210615824) (lf 1368227) (lf 1368227)) (node (lf 1908933) (lf 122609103093823) (lf 1908933) (lf 1908933)) (node (lf 131407344877742) (lf 7748461250260765179916) (lf 131407344877742) (lf 131407344877742)) (lf 3539279))) (node (node (node (lf 1122439) (lf 783715955829489692) (lf 1122439) (lf 1122439)) (node (lf 12886327468) (lf 7896071249239915102252) (lf 12886327468) (lf 12886327468)) (node (lf 65426915254343) (lf 1062972118746890278) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 8560090982201348735014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 981891933365026870) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1135006070466002996) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 1098987168514957382) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 882806686598266936) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 136350381572192) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 9298140903429819285568) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 7305739390291907379208) (lf 8121098345) (lf 8121098345)) (node (lf 3359023) (lf 9003074085033454960744) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981531652258) (lf 7895990175650529263644) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772377291) (lf 882780300131205128) (lf 15772377291) (lf 15772377291)) (node (lf 8255332403) (lf 8707908114877520871436) (lf 8255332403) (lf 8255332403)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 96218878664843) (lf 8043618171436002656284) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 8560090972305744085012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652990688889487364) (lf 878300894926897196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 1116987273641721900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956297300) (lf 1004410481391730744) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8389615675) (lf 8560262118987189125158) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 963875884313002048) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 9150422830154240180278) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990819) (lf 1099000919121363032) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 8707809059874974351416) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 1116987273641295888) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 117655261069396) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187)) (lf 3350935))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 33538124898317) (lf 981870486714220572) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 1004403881905946644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1098959680723976212) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 107214061289518) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 95665028497454) (lf 64325524299797) (lf 64325524299797)) (node (lf 1126021967331868826) (lf 122610042732604) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084845) (lf 1098971775351881770) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805747849) (lf 13087014990) (lf 10805747849) (lf 10805747849)) (node (lf 35738222026781) (lf 864793390553235514) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 1098987168514752572) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 105559559241744) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 117655261151318) (lf 15503909063) (lf 15503909063)) (node (lf 15906676909) (lf 9002758782482003574796) (lf 15906676909) (lf 15906676909)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 13086867472) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 6862999537914772619308) (lf 11745452175) (lf 11745452175)) (node (lf 5973385237) (lf 1099000914557960212) (lf 5973385237) (lf 5973385237)) (node (lf 66528440393833) (lf 9003056024455457079316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570256915) (lf 107214464090164) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 837768494254080052) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846086340636) (lf 1044957722250641476) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 140754468897004) (lf 1044932977064640562) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1116998268757852224) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 765686707470549000) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 8560235113882099269700) (lf 3522847) (lf 3522847))) (node (node (lf 434181) (lf 6715389547731715719196) (lf 434181) (lf 434181)) (node (lf 15637979273) (lf 1004379691844468744) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323242088) (lf 9002839847275296391180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424599))) (node (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 963864884029276204) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 1004411579963850794) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283609) (lf 7231952430489609371686) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981046450943836164) (lf 107214598438966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 98963563380788) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1004421477716131914) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 972878680487854136) (lf 2056383) (lf 2056383))) (node (node (lf 2214830093) (lf 136350381572208) (lf 2214830093) (lf 2214830093)) (node (lf 11806492703664705601592) (lf 1116998268758130752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355080093924) (lf 8560117987306438590472) (lf 136355080093924) (lf 136355080093924)) (lf 3522863)) (node (node (lf 466983) (lf 6862999529118679597084) (lf 466983) (lf 466983)) (node (lf 1941707) (lf 909801897895477256) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 747678906030800916) (lf 16443662547) (lf 16443662547)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 129204227498123) (lf 9297996768450533867548) (lf 129204227498123) (lf 129204227498123)) (node (lf 63228026216531) (lf 909804096918732812) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 7305739396888977145876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11610988683) (lf 107213927120940) (lf 11610988683) (lf 11610988683)) (node (lf 3825639475) (lf 7896017207143898185774) (lf 3825639475) (lf 3825639475)) (node (lf 2040025) (lf 972878680487878712) (lf 2040025) (lf 2040025)) (node (lf 114248065300118170422165562) (lf 8560090984400371990570) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1761431) (lf 107215269396544) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 100062001217590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1099005867393450088) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 9002983986652628320312) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 864790088797028368) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 119854284357716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 6124985642184786214924) (lf 68727060930605) (lf 68727060930605)) (lf 3473729))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 1134992876326518812) (lf 7315365933) (lf 7315365933)) (node (lf 5973385299) (lf 1004410478975811604) (lf 5973385299) (lf 5973385299)) (node (lf 7986667575) (lf 8707745989688981749780) (lf 7986667575) (lf 7986667575))) (node (node (lf 95667109314694) (lf 107214061436974) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 9298122879135705120814) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389402715) (lf 129749620613180) (lf 8389402715) (lf 8389402715)) (node (lf 8389566573) (lf 8707836073776157229098) (lf 8389566573) (lf 8389566573))) (node (node (lf 14563844233) (lf 117660831105108) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860085) (lf 1135009369000886330) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611204) (lf 7748299118475156291592) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408145) (lf 972892974139195452) (lf 3408145) (lf 3408145))) (node (node (lf 4362346525) (lf 119852807913488) (lf 4362346525) (lf 4362346525)) (node (lf 1630405) (lf 1117012562409160794) (lf 1630405) (lf 1630405)) (node (lf 7584211051) (lf 8560054939110678544396) (lf 7584211051) (lf 7584211051)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 119859854393360) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 810742497369554988) (lf 16040452239) (lf 16040452239)) (node (lf 7852433477) (lf 122606687060006) (lf 7852433477) (lf 7852433477)) (node (lf 66528305946681) (lf 7231889380094826070054) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 1135006070465912884) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 864790090944610356) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1004413780866187334) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 7969876243231931924530) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 119857706958938) (lf 10537361555) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 105560633147456) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503777959) (lf 6789203534629336137736) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 8707836088069808390212) (lf 3309861) (lf 3309861))) (node (node (lf 3691372583) (lf 774704903452196892) (lf 3691372583) (lf 3691372583)) (node (lf 15638143113) (lf 1004396184519131144) (lf 15638143113) (lf 15638143113)) (node (lf 1657395039200706664) (lf 1062926485121630220) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3211609))) (node (node (node (lf 10403029131) (lf 107212853329948) (lf 10403029131) (lf 10403029131)) (node (lf 63225878437907) (lf 94564443127852) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 105015306321970) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 9002839861568947552294) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981059645553156100) (lf 107214866645050) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 963869283820683316) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 7453367412465659838520) (lf 1958079) (lf 1958079))) (node (node (lf 4093878293) (lf 1135043458626453624) (lf 4093878293) (lf 4093878293)) (node (lf 12953526433) (lf 6443139150) (lf 12953526433) (lf 12953526433)) (node (lf 7449960523) (lf 891787497708158984) (lf 7449960523) (lf 7449960523)) (lf 3309875)) (node (node (lf 7046750217) (lf 8043591149838238384156) (lf 7046750217) (lf 7046750217)) (node (lf 15906463885) (lf 1004421473286946824) (lf 15906463885) (lf 15906463885)) (node (lf 16846315731) (lf 7969741118750436147220) (lf 16846315731) (lf 16846315731)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3260781) (lf 90119) (lf 90119)) (node (lf 1333122668064718856) (lf 7084369465202851627036) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 129755929673868) (lf 1099000913752653832) (lf 129755929673868) (lf 129755929673868)) (node (lf 66528306159669) (lf 765693304540315668) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 963864884700430380) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348821) (lf 1004418177570586674) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 1098969576328626214) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12147990677) (lf 102265521045562) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 9298140896832749518900) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 1044957723190165586) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 9002893914660080746552) (lf 8658067569) (lf 8658067569))) (node (node (lf 720662262378037388) (lf 864776894657298448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 1135024762163740750) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 1062924286098374664) (lf 16846266603) (lf 16846266603)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 9150449837458353291292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 1044912086343999500) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907278172292) (lf 94568939651116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412501) (lf 837765194645454894) (lf 64324987412501) (lf 64324987412501)) (node (lf 8255135819) (lf 1062972119954849848) (lf 8255135819) (lf 8255135819)) (node (lf 16846315739) (lf 7969822195638356869162) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 1135014321366990912) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 1135007169977679926) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 945863679390810172) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 1116991671687872528) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 138546787385428) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590572) (lf 9002677717688710758412) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 89620666875920) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 9150566931048665137180) (lf 15906218125) (lf 15906218125)) (node (lf 7852433491) (lf 1004418175557320724) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 8560235087493820203028) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 837768497676632116) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 819754094670823476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389402709) (lf 909834883244310596) (lf 8389402709) (lf 8389402709)) (node (lf 139105067245805) (lf 7748461271151486107698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14564139145) (lf 13087014996) (lf 14564139145) (lf 14564139145)) (node (lf 35738221977629) (lf 981886979791339578) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798663) (lf 747672308961034248) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 1098997064119550012) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 117654187327504) (lf 1319069) (lf 1319069)) (node (lf 14564253833) (lf 1135043453861691504) (lf 14564253833) (lf 14564253833)) (node (lf 7449731119) (lf 9002812825677532119052) (lf 7449731119) (lf 7449731119)) (lf 3359055))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 12886327468) (lf 837764095133827116) (lf 12886327468) (lf 12886327468)) (node (lf 48934106587207) (lf 1004418176765280294) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 801731997163995174) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 107214598160438) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 98962489589812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8657838113) (lf 1044957722384859206) (lf 8657838113) (lf 8657838113)) (node (lf 2105591) (lf 8707908135768241799218) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 981890278326222912) (lf 516143) (lf 516143)) (node (lf 8121032807) (lf 9002812823478508863496) (lf 8121032807) (lf 8121032807)) (node (lf 3260715) (lf 8707836095766389784658) (lf 3260715) (lf 3260715))) (node (node (lf 127005338427527) (lf 9150359765465805717532) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175256455500754599946) (lf 105012487749640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896979) (lf 8560262104693537964044) (lf 7986896979) (lf 7986896979)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 10994736874783114616842) (lf 7084387479601361141788) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12322920488879339945998) (lf 1004400582834143244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306045013) (lf 6789203541226405904404) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 981879284283686956) (lf 133602945163411) (lf 133602945163411)) (node (lf 12691900407449987498068) (lf 1098983324385181746) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854497302006923448) (lf 8707745999584586399782) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 1116991671688364084) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925315) (lf 1044957723592818776) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 7969903268128231079992) (lf 8658034785) (lf 8658034785))) (node (node (lf 86321998758028) (lf 1134992876326060048) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630403) (lf 138546787385422) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787)) (lf 3244349))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 4094009387) (lf 85768350056476) (lf 4094009387) (lf 4094009387)) (node (lf 120410953375891) (lf 1004393986301149204) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498612) (lf 972858889278554132) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3154255887) (lf 810743601377476654) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 963865983540953134) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 122608834625596) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 972870983906459690) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416376969) (lf 119857706909774) (lf 12416376969) (lf 12416376969)) (node (lf 1126004372998013082) (lf 1116992771199860790) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827461) (lf 8707493781512778776584) (lf 827461) (lf 827461)) (node (lf 3326211) (lf 1098986069003108412) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 1135009369000722448) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 981902372954128470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726061) (lf 7969741114352389636108) (lf 15906726061) (lf 15906726061)) (lf 3342661))) (node (node (node (lf 4764917767) (lf 102265520603152) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 1134992876326617116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1062930883168428052) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 8707836061681529323540) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 107214463991860) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 837768492375031860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846489043028) (lf 972885278027612228) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 140754468946164) (lf 9002839868166017318962) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972878684649324680) (lf 136350381572180) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723839311901) (lf 105558754050112) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 8707610875103090622472) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 7969885260326791331908) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 1135026961187029008) (lf 1400995) (lf 1400995)) (node (lf 1613961) (lf 122610042732607) (lf 1613961) (lf 1613961)) (node (lf 62129856946281) (lf 7969822179145682452492) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 1122437) (lf 810737553593761820) (lf 1122437) (lf 1122437)) (node (lf 1573038) (lf 864785692898099244) (lf 1573038) (lf 1573038)) (node (lf 48934106488855) (lf 1099000915765919782) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 8707664934791293583398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 100066497658934) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 963869282075836468) (lf 3825655861) (lf 3825655861)) (node (lf 942181) (lf 1099000917913403462) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 891813885987225656) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 136352529055840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 105560633245760) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 7453313342881852227592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408175)) (node (node (lf 1035923583015338118) (lf 783712103512260636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 1004410478170505224) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 9003056020057410568204) (lf 7718199347) (lf 7718199347)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 837755299040804892) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757764691) (lf 1004410478438940684) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582389332) (lf 9002812830075578630164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997285959254020) (lf 837764099630121004) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061900174174208146) (lf 1135001672419639340) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711885015) (lf 1004411580903374904) (lf 16711885015) (lf 16711885015)) (node (lf 8255332411) (lf 8707908129171172032550) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237139) (lf 981890282822516800) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 864791189650931766) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 1062977062656868447) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 9002956965054864048184) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 95663149137936) (lf 778273) (lf 778273)) (node (lf 1459221260487139394) (lf 1117010363385823316) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9224444023324234301610) (lf 8560262102494514708488) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 85768350105628) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 81370236289044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 7748515297854340235284) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 95668451049518) (lf 5301985295) (lf 5301985295)) (node (lf 7852171285) (lf 1116988373153251374) (lf 7852171285) (lf 7852171285)) (node (lf 1126021967331803290) (lf 127550328660028) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389615733) (lf 7969876238833885413418) (lf 8389615733) (lf 8389615733))) (node (node (lf 12416458901) (lf 10939662414) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 666607515668217864) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 972888576092618812) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1116998268757737488) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 1117010363385905238) (lf 14430036103) (lf 14430036103)) (node (lf 16980484269) (lf 6789167508031340363788) (lf 16980484269) (lf 16980484269)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 10939432976) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 7084360466799689891884) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 1004396186532397094) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621122665) (lf 9003074038853966594068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 98966986162228) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 9297996781644673400884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1062957271447494724) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1062947375842558002) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 117660831187030) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 963875879145603136) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 8707809066472044118084) (lf 3178789) (lf 3178789))) (node (node (lf 827445) (lf 6862963500321660567580) (lf 827445) (lf 827445)) (node (lf 1908953) (lf 666607518017028104) (lf 1908953) (lf 1908953)) (node (lf 1657386792662171752) (lf 882782497342455820) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490135))) (node (node (node (lf 2885804043) (lf 864780749122306076) (lf 2885804043) (lf 2885804043)) (node (lf 30240126951443) (lf 1116987273641574444) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215151174) (lf 1004418177033715754) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283577) (lf 7969822193439333613606) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981059645553156114) (lf 1135007172595253302) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8120639543) (lf 1116991671688134708) (lf 8120639543) (lf 8120639543)) (node (lf 942147) (lf 1044946171204460618) (lf 942147) (lf 942147)) (node (lf 2023663) (lf 1044936275599523896) (lf 2023663) (lf 2023663))) (node (node (lf 4093911069) (lf 136352529055856) (lf 4093911069) (lf 4093911069)) (node (lf 96718788228421268288241696) (lf 1135012667536048192) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227)) (lf 3162419)) (node (node (lf 319497) (lf 7084360458003596869660) (lf 319497) (lf 319497)) (node (lf 1663117) (lf 1004413776705437704) (lf 1663117) (lf 1663117)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 864776895999770652) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 1004413776973873164) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 7453313349478921994260) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95118293049477) (lf 963877534184423468) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074931) (lf 810743596881182766) (lf 4094074931) (lf 4094074931)) (node (lf 1794139) (lf 972882535221231672) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 9002812842170206535722) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 105564055928896) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 981884780365381686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1099008059235991647) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634752) (lf 8707908139066776682552) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 86441664369572614215221262) (lf 98961684070416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 1117012562409111636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 6789068428839538032652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 8043744272225569259548) (lf 7315234829) (lf 7315234829)) (node (lf 48933972369477) (lf 891794096455729172) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 95668451278894) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 1135002771931267118) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510305309) (lf 129757338239036) (lf 6510305309) (lf 6510305309)) (node (lf 68727329366077) (lf 9003056036550084984874) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14564139157) (lf 119857706909780) (lf 14564139157) (lf 14564139157)) (node (lf 33539064438813) (lf 981886979388637242) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 1044950569250865212) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 6443139088) (lf 6509830173) (lf 6509830173)) (node (lf 13356277897) (lf 1135026961187078234) (lf 13356277897) (lf 13356277897)) (node (lf 7584211047) (lf 8707628891700623392780) (lf 7584211047) (lf 7584211047)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 10939531280) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9297969755648862617644) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 882796792805621798) (lf 5704818709) (lf 5704818709)) (node (lf 66527500640313) (lf 8560054953404329705510) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 1135014320561684532) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 864790092018352180) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8560172053591711318066) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 119859854442586) (lf 10537361547) (lf 10537361547)) (node (lf 95509714830349899516968988) (lf 1116998268757901376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266164902) (lf 801715504489578504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 9002983993249698086980) (lf 3326245) (lf 3326245))) (node (node (lf 3691307015) (lf 7895981168451274506268) (lf 3691307015) (lf 3691307015)) (node (lf 1044953874094915720) (lf 860285394489851912) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1990771) (lf 1098955282677465100) (lf 1990771) (lf 1990771)) (lf 3277145))) (node (node (node (lf 11476770955) (lf 89620667334684) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 94565516869676) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798002144061571222) (lf 882803389875388466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 882796790993616934) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 963877535123947578) (lf 10537312403) (lf 10537312403)) (node (lf 8120705081) (lf 9298122882434240004148) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 1098989367538212938) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 7748515317645549535288) (lf 1827007) (lf 1827007))) (node (node (lf 4093878285) (lf 774704900767711248) (lf 4093878285) (lf 4093878285)) (node (lf 17248559289) (lf 7516880974) (lf 17248559289) (lf 17248559289)) (node (lf 8255266891) (lf 909801896486076424) (lf 8255266891) (lf 8255266891)) (lf 3424565)) (node (node (lf 466953) (lf 810733701276532764) (lf 466953) (lf 466953)) (node (lf 1941701) (lf 1044909887320743944) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 8560036929110215540756) (lf 16846315699) (lf 16846315699)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p29267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e32816c5310aa6401a0f3c6f50de2079c131502b8e361b42814c5c306ce02bc12750278b8616742ec43778e160dda812c525005e1eea7d1c5251f45408e294857b00e6400c10790219f5a1d5a80fd0070e321c0280ec38f09c60eea338c6710d021c0280dc079041d1dde41687769ecb07fc0fb8e7482a714b42948f64829f053c0d18152a03303a421d42d186ca0b427f0c3611fc1405e018839aa02b0e3c02e83ba83df0734031825b03dd404e16a8f8ca02320ec3b6474b906a1d2a807c1cb201b04740a8419d8c720672805c71309b2170420885db20133ec43e350078d421a7c28c50058b1a17327fec1cd03dd3e360e68f8c9ff70da41c04ff38a6619ec2ba49ed8d461b424ccc9df04ca27b24c9c99904ca264a7f5c5c30bb53fa62e181dd04a13f963cf87f18fe61fc27f1c36505e63f860e2837a833b0d940ee85c304a206741694fdf808a03640154fd58236072c18381509fa71a6c0ad831c9fa313841b586af0e01327e30080e9052906462f885190c8218ba0c7c18f03420642396c4f91fd6169a28dc54b00a20ec227bc51b09ee3c642988f1b0a663c7429a8f01007a1cb477a87bb856608f40ec472d8eba1cb43d684f71e3214d47808385007a14cc78e851b08ba0e7a3b1cfdf1e3913de27b8691840635ca346c6910dce1a32394c8050eb11c8e35e85a689ef3f9478e872909ee3c0429c8f1b1faa3f8439484f71fa63c0227bcfe51e3a327c2f18f1309ee13d439480710042146c28084ff08ba0e5c3d287230f761d8c6e780811fa23c3a7ebc7b10f493f461f5849f08711d8e1ca8fe50ac21d8c29e4c9f9fc63c6c29c8f01070a1ca4038802100323f9478e851b0a0213ec6518fd10f4a1c8c3dd87f70ec6373c040807f1e1e3a9c2c084f907d6150c24f8e770a823c241dd85030a0213fc27d81f108723f123b1c51b1fca3c7439485391e023f443d6872d0eba3fcc00c8c9f1e1e3fa43d287230ec601c400c850309f608c42c081f9041e3f5c73b4c9f993e328c0458089010a3a9c1188fc71f9a38827e8c385073600dc6e7807d1fa13f8e2cc87291fca158429e8fd31fc53fae401882d0fed3f8e7f287291faa3c747f0cf0f0102373c01a81f91cee3f8c3b187230eae3f827f1c7291e1e022c753857b1faa01c400c850309f6083c7ebc24b03dd1ca67f28f1d1fd6140c2808ffd1ff63c04021802b200e3f8c71080390a723c6c28d8fd71d4e08cc0ec875b0e52206c80250078bc6179478980e91d91401635e84610c353f8e7f5850309f6327c65181f91cee07bc12c8fe2a00700d411f81d8a00315e42d14ffd8a06140415b82a51c423b2402080dd00553fee01e83851fd63f9478e8ffb007e01046e78e211f961eb4396875d1f8e08c47f44ffb807a3fac7f28f1d0a36140c280802b1ff61eb4396875d1fd200f47fe8ef49fff05c407d4ffd856608bc0ec4ffb870a3f2c1cf8e210896037c7894ff98af608e42d14ff78d7e16927fac1c702993fce29c803d1e013fc60538183030a06e27f7c39b0b4e3fb63d48805903e20127f5c0571fcf07e473b4fe58a3614ec7808385007a3f943ae872d0f5a0e6a7f2cfe50a763c0401e851b0a0613ec64f8ca31fce07640fc82031cee35cc02b81ef04b23f8c71082b11de93f667ec87629fc7140c28080411fc53f9e29b8fe71e353fa67eb8ea69fcf08f477a4fd78a0613ec0fc8fd69fcb14ec780803d070a146c1cd85371e363f5403880190a0613ec3d287230ec607e473b81ef04a6092c7d28ea69fc700ac09a80d89fc3146c0ec8fdf85663bd27eec64f024e0b927e7c07d1f9d3f6e3dd8fd9905a1e927ebce7704a607ba7eac233047e3a9c03f8dce9fa714e478d8579071214ec78e851b09fe01c401280210802373c11f86bd1f72200c39187bb07d6127c25084391e253f461c28fcb1c42327c651839b006e00c46e78d731f9f01ec7e6c135025206e27e5c52b0076118c1cf4fc98bfe1abc14b4fc78a5a0adc0ec4fc58c9e049c23f4fc381f61d6c3a2c80d0e893f0633486730e013efe35184b49f7b01fc05345a98cde19fc38045a58b5213b42d24fbb826e04ac0dc4fb98af2169a7dbc5190b9a17cc38046d580fe094c11340d981b603640dc46d38da61b9436a4f8783a20afc7c34fb5846e3e9a7cecf9d0ec53ece37185db10723ec641d880e9f5f20b43dd47b18e461ec27d6c82d0ec53eae14d810c9f5300840864fa780063e962bd820e8fff04740dc47d38e521f4a392c7250ffd3e8e35f85a68ef71ca43bd47b38e4a1eca7d0c7c30ed13e7e3dd8f9d905a200a7cdc7070bb53e6606e810c8f871cb43e147798ef21d9640f87649f2f037c0864f958fde1cfe40a873e9f270484092802a823f048c08f802a9f23046408b802a9f1f02bc0644f8d80c607c21bcc36106f13e2e0418255045518ce15d80dd052918b631984ff0c592c6e17c82fd05de2c6a4e1c9c3137e122c4dd4f899f1210f42288efe9f133c042228f129f0f03742fb82949f0b068c0d5818c9f07071c08d81509f0306947bfc1ad03193de622e84451e2d3dde7bc8f7f1eed377e6e182a51bbd3dfe156829d1db13df637686e504320cba7bcc2a91ef13dee37686e502c20cb27bbcf771ef30acc14f8ece9eef3b041528efa9eeb016c02f81b89ee71bac372816d09693dc6022810c9edf00bc01c80351a41) (ReplayFast.packedGroup 6 0x154c83550c58192409e81385daa1771f4c3d550b98366054285ac39b21271eb43a950898ed61d5202ac05300aa06e2837c72b0ea541962a8905b8a6215d2829c19f0ff940b606385d9204f1d0c40c50238a62425a80dc4c715ed405e05880c89fe3082418f4fef81d2180414b4fe3801e006c0864fc783a241ba7c7c0451fe1210e1c28fee90830734862483f839a42ea41ec36d20b5067617b819c9077073485a4839839a422241ad0a7212520ce38390268e471494391483186d642e2417c36720a520b61b79064904b0734816437786c20dda1cfc385073d207e11f9022902b0e1480b47f38b02406a3f4c0391f8d1f8638b8fe28dab073c36a437b86c20dea127c367049d1e8e0e08f8e87570e1c1d543b1870e0ec2169c36505a509461b38250849b0d9c12643e987120fa2167c365059d0dd61b0837486e70d841b9439b870a0e6a1cbc385072d109e1c58426875b0e1c1d643af870e0eba1d9c3870765108e1c5842288570e2c215442587161092207c4df081d1d3e3d1874e8f431e8c3d047858f461e123bac7a30ee91d0e3d18742833f1fcc0cf474d8fe61d323e5c7f30f951e563f987e08e831fcc3a0400d8f2a00323c9c7950f251d7e3ca875e8e731e5439c472b8fd21caa39bc7e90e6d204e40a88128f9320543e44771902a1dc23bfc8250efd1f5641287d4903720d44194789906a1e223fcc83b0ff11cbe41d872e8f8f20ec3e3478790761e1a3c0c83b0f012036406881a8fcf20343f347df901a1f7a3c8c80d0f211f9640f87e48f7f207c3df478f903e1e3a399c81f0e651f7641787dc8fef20b43fb4721905a1c823e7c82d0f9d1b8e41f86e29003210c37147fd90821b8a3fdc83d0dc51fe641c86e28d3b20c434e45839002160a27cc7f909f11fde3fb84f88eab1ff427c47538ff613e20cfc753033d1d463a8819e8e9f1d540cf472f8e9e067a006c72f00191cae395800c8e4f1c9c00647218e4200323ddc5250f750c6e1b1831a863b0d8c18e431f86c60c7a255c4db095511de26e847688f3137423c440d89be1032208c4df08210f9e1c483e687d70e241f543e587120f92214c38b085142de0e790b6a13f0dac84f4fbf89c23efa1c0c369070141ae0e6906aa07f138c81f5083839e420a82fc36b20bd41c61c99070a18f0c3482b50138aba404a858c7171fc140de2c0903683cf02ec0f350198c0240627e5c3851f95400e29490029f9307447e44fd386c63f4a28dc3870a35098e1b782628447073c1114227839e089a112c1cf044912c627084b087e30e441f8463383a218ca171c36d05c50b9e1b682e685d30db41744433872610ca195c36b06550ca61b5832883e307340f841ed839a07b20f9c1cd03e508a60e782289f17073c7c5429183a20a4214ac1d1052910ee1c9843a886b0e4c21a41eb839a07aa241c4e309051206271848088ff138c23f42e186da0b82172c36d05c90a660e8829885270744149429783a20a5a115c1cf04550eee1c783ba88730e4c21c447b89c611ea23ec4e308f912e627084b8896b138425a44b389c212ca25bc4e1096d42a61c790b0a1470c2c854507d8932428a834c39320d141360e7904c8a2f145c83e4fc589c63f1264fc1d1193d3f761b68fdca18b3e340f8855307bd07be2ae81eea18700ec1ce50c181f640c41ce50bf8806063a85ec5070c551d864128760a1770474844814a8faf1fcc3eb4783904a1e0a85cc2130651429630c839d0f5a2072843d0a5210d42de12a8083044d42d602d90ad1ff942ce02b806307bd42c6031855d077542be0e886a50d3e0a62856c0bb017200aa1cec385073942ae284801f1ff942a61b6864502360b927bec1691ef9429e853844108b6115c71b50a7a14e113c2258e38a14f39142318f52886f0e4c21b50a5a14a37ec2318e88a14b113c2258df6a147047484550a188c6113c7aa509f8d4a0caa84ec48d09122d92274c4d909d137f66fe8e8102f236ba84dc36d02360b8284cc7ed1047209441150959b0a34b40bc8d3e9a4342540be817f1a41425e2a98574a12b34dc0bd8d28a12738fc7af84431eb1424637386ef0d95423e1c2803b01f240c41ce44378c0210da846c15f0132061a845c4e30c960ed4240508989c63e34835864b0901421e7018e93089a3a42842cc551a16113466d443781d210da841c3910b2a1462840c04520ff090c7de507d8a12007c0f8432d86d60cb283dc1a10356052283cc57b00e613e410787fd0ed71e543b55077835206dc0a45075a0c641ce0e381ab031541c606f8438a0df0a64015821f20db05a4197506b80ae07c2834c4e109c610ca833c55b0aae1c02832c2130655418e0e38148a0c30e4c06f8436a0bf1a9419643818e360e0282ec393086d416e08d82e6a0b307342a981eca0af0da40e58380a0ab02bc1b285c30e263fa47d8c5db0edb3ec43b65053815e0942197c36b065d41461b586a5065d413e0b0818ca09b16540458228a097172c2e48518a093119c2494399870a0e62823c073042140d611c9034a08b0eec1ef50439f5a1cc2820c6ef0dca1a3a81fc11d08fd40f601b839ea07706840d5814aa0730dac2f985f7065540de03c8210873f149c1cf50358a4e15ec1c28073006e08447ec839e8f5b1fa43d65033834206ac0a847478fd21d1a818c7af0e931e543a4502f89fa13fc3584f8d8aba)) (q (ReplayFast.packedGroup 6 0x48be35184b0a2fb094c8be522d8a0e07c27e1c2b102f23f0c0ec522b8a0a3ff2914c145026606e2913c1c7030d488e03a9222a44b150402683aea44715e41f451bb81a246ea823c57b0472411a910c2d503e1487e35286cca43b0b5414a521b8e9203e290cc11d08f9485e37786e70c4e1b328c7c64f231d485601e81d88f1f07641ae878f0eb134ae01a802f1a55484e10c816906511d9e01c8319019e08443b38fad0ef61d5c14084ef03b145e615f9178a42342ec1ce506f807a0e620efc1df03c241ba907c0d70bde10a2906c5370c61482e0058280a41315ec2d352078eba1d1c079482b8f4220aa902c7110cca480e41587a106f54806388837aa3ff143431451fd894210a2897c1c1225d47ee1a18b30a3f30e747f685a2a3ef0e7485d8426a3eb15ec39151f389420faa8f8c097098a3ee28f7d1391f7147b62fa905ca3d31b0c8ef51b58cf205428d8c50d045532e67ec839a9917037414c4be7a3621db44174b2585e62c925efc29b17be0a7c8da8cb904062f9a5efd1e91916080c8da8bdea3d70dac1b6836f03d6006c14c850703d947a61b5836d06de0a4c1488507003607ca04ac0730129479e2ca808b045547962bd87f6a3c716041f446198a3e0a9c2f28618a3c317bc3fb51df8a5207643948fb8a3bb1eb41cd4b9788ce2e5a89ed13d03b1476e2a083aaa3b301e42c083eaa3af01d404b51d5866a0d3c5a246198cb2116c30c51d38bea18a28e8c03901f1473e0748601053147363ba8800a3830dac1b791c0a39717dc1494ad7866a2b5a8e4c073012d471e18c857b208d47164fb89f5066e28128e1c659134d470603f8222a37f17bc06b8426a37b076430c880d0eb546ee3a380f884cf0dbc1b48266a3730dbc1b4826ea36f17d483851b586da0dbc8d9c05703d546c62e185d8a35f0d8c34a87f8a2db06940d6916ca35b1c5487fc1c121fd46ae21884828bf717fc2fd42cf8c7209d417882cea2af15848ab83dea25702dc89551a9823a052a8d3c19b019145be0e180b122de13a28d2c16d0d5e12d2871d0e306f5468e0ab91a18d2a0c728cfc5b70da1467632682e8a27f070c89f519b838613a2169c63d022a0b4a8ccc7830f15174e3f687ef1046204c33386df0ba5465e08f802b050a0b928cac5c10bb13f7e03f81cf1fbd464e26284c3174d464625e84cb13c1433e2b690cea31f049c241518d8c6e19928c5c15d030d462607380e30371461e0c6904f02be08a28c2c36b02c206e28c1c161065d46060b183ed096d457608a915ca2ff0a6c8b38f768f131e243cc517d8b16089a870c1c521c145ee0b0905ea2f317dc3174ae18ff22b828bbc213065d44de38981c3226d45d63e984289ee71b947b947518ea2031a8b9c03f014d45c68b88167052145c664f82930bfe12d28b7c40f0f921fba8b6c0a5030d45ae13a8fd2a2d309d418e516781ba0a428b2c1270901458e08e84808f0b1e14400516187260e44259515f82c2062a8aec63d05a1456e1f7816b096d40b638381bb0b3a024c816515982ce06e28abc0670191432e86580c88edf1e243b75117808a029a3e1c411081e15043e183ea9ee705b488b8f7282b3056418e5155812a454e39c87aea2a31cac3b447258e4a1e9a8a7c6f50da14536356821b065d015602080550055452e7a38e2f08c63ca28a4c11b0299451e27e850d0c5d406e10c901aa28b082419751438a6618ba8a0c1c7031944fe05880c6a27b443c1ce51378b8202c4816513383c6406e146802a9627084c828431f82ae0c7a587c5c31fd21db42ec4b0b82ba057c015431f86860c7a57bc16303192bae2fa90608ea31cfc3a84ae1901e1762501c16120a1269e4d38b0b20362c4c1388a0303921c6c570840313da2bda570c18d02c62bda564c53b0c5d269e5858b0f22662c4c89b826515c21c4c4d381c3140602942db86d3031e3e14124825304262b241bd879f0f962bdc0b186a315d52b2617582f3159203fc17382e10be20a5a89bd13704dd44ee37386ef0da144e639c880aa26f44cc5898a0303921c6c89ac0a50b6e413c0c686d102be1a841158248a267406c58551318d4a1b42897c70b066e43fa896c6470e0144ae2e3840e8bf717ec380424f8b8e093a894c1c9209d449e1f88406a24b1e7c3f884e88f871f0c3a95123806e025a890c5930455447e2cc86d0a23b02bc2e1902ca1e70d3c87950d9a196031a501d0d91405446e0f182e722331bdc13150d9a1b22c2a18fc695063d445e64f832c8fff138c3ff511590361e62582c10501fe00aa57bcb0509762bda889d0d30bb144462cc8406a1fb1c5487e510f8ebe1eba886d0110e75442e0d98148a213047c1735107816e1042882c6af0971440e08d82e495d712dc57583e121bb170486e5101815e43fe1bc90e3018d43f687490d50bb143ee0d281b3029543e62a990f780ae3ff287ac5531ff943ce3858378a1e3058c25b50ef8b82103a876c0b10b820324875c2030bb54346294823f20061ca42d3420b8d2a20cc2e1820b101e40443c390d1049d1b660b686af096d177637b84808baf177436c85d6a1d306f4873c71506f14396105824ea1c71d043cf50e18e2e0de286fc14f02360c5286ec0b1081d436e40985daa1b3132457b50d78d4612da86ac7a11031434e86684e8a1a3066c18f50cf8b82176a866c7f1102d432e3e3873aa193) (ReplayFast.packedGroup 6 0xdc1ce87a50f5e1eac7d787390fce0fac2bb80c1012e135411686b30b71035604781a90362138406a818d195a05fc51a40d589c2023c05981a90362148401b839d0f4a3ebc91b80c1031a28d2060c0b30afa13845cd808f080e1664925817519762e745a88713090a444a059d24b19e233242908037088a0e743d287cf01aa33f429b80b3241e32142fb82bf0c6211a40bf8cb08167492c678844519fa00dc290839d0f4a0e2c27184a5094617ac5c98b7d083a107c05980c119ea0f0466e854107521fdc39085c500e6103c3e5858281832df42718b93179a135c235846719ba10341e287cd137e2fdc060874e8bd7023c0d481b1097a12fc234818d147911a604781a9036216dc0c68cb10476277206ac08f2221003692580b50de61bac27184e107fe0f2c1e783bd001a33c467a8cdd087a119c5c98b91097a1b44531400da4960e2403a847301aa10f46898bfd19c614742bc802d009a150491b84690f8a1ed41d88419001911ce1018bf888d31efc3998b8681ab01d427184d709c212845cd8b7b172226f45ce81c3016217043898473179633ac67184110af211ac23487cd0f9248dc3a786e30f8203542f5917488e70e2426b846708e62f3c68984e90a3a15e43f587c70ff217ac3e14cbb89c232345cd8a7b099616dc5d04c8d89c213242668a8d0b6e2efa626d24b011e06a40d884e1188a062462384a1189a28d4222843d187a0f2c6244c29894213846148a7b13c213245464c29894230a4628851d0af248dc7d788031f721b0c61c4c29985231360bf8c389853138451a8a45098e16dc5244bd18a462ede01a81d8976b12849074b87900a2e1a5d9c5f701ba0afc14b4b8780ea15e41f5823f00ea47c25b1c2d51f0d2d4601a852309c608ec6568cb5196632c4250839d0f4a3ebc3e7923709ea108c2338caf215207e462e4b2d8a5e485255dd1c922a60e7a393c7d30e4d067684c8666816b067466a8b2d1a0e111455d8cf9016a149c2bc803d073e1ea44028cbb0d8608f42d34b2d816a067466a84e309c20e4c80c8c8d249a313401d845f019e0e7c3d7874901ea05f465d442980b240720cec429033a341a39ac6bd174110a692681b703520f3c1e5814a833b06741e58d0e833b067423383bd19cd02d605a8c290806346205acd19157633e405a853707fe335401b924b1a0e12842048445189a10a49258d0707321e9424e87cf22f2483c646442989c22dec5cd819d0dd61be4687848b173e1a3c1758313173a26f44e58b588813023c0d481b109c203b40bd81890942112451a42b589162e7a05acd1d157633e403a8d190812491c05a8c4d02f6025c39a8745056902d605a8409806e0ffc66a40b587fe02d468e8cd508ba14ac1ce87a50f9e3ebc55d8cf900ea178c250923707ce10a42bf80d5157633e42508d1d19aa11740ce8bd109c22e6c26b8b9d137a1c4c0e180b10812402a15ac03302f6118407e82b519752cae11c91f49653486c3d74abb95760fdc6144abd89c228f45d084bf174d2aee55583f51a32023c11f82491976346404786f30dd606a40d886d1031a1b0c0bf89e89557138454ec08b0b2a0fc223ac5f7052d102623a84730816102482940b5a49a341a059c0b3016a1c8253ad1150d8928fe27184e12489093e05b824e833b067427184e114ea28fc5d78a9d249a341c250844519f20fcc66a4a9d836e06a4626814d20ee117c1e98cd4947f1bcc3758a6d14c628fc544c4030da128fe27184bb09c2132451f81a90362063253ac4e109c62e445c986f30dd606a40d88a6d097e298c5198a7519f212846839069249a17d40c484030d9529d627184e117222e4c25f8a33035206c41fb818c94db138c27084bd098e2e42531c4e309c22e6425d8bb2931740c407a481989221e9e3ee87a6833b067440c84e309c22ec49298bb490330bac271898b14c61c4c40c8b511fc21e7440984e109c62e0c37986eb097a175c88f8b8690331c4c4c582eb0b82176c40c87a116c5298e4c582eb09c62e145b289c713971c542e081c11333436c1bd498b97a2138c183831304ca26644c58b8516562edc55d89c701623fa43868fb093171bcc4c589bb8b6e40aa4ccc4e30b8617045554993a19a176a4c5ccbb04ca0c4c183830d045a138c0d481b1131602940c3813f249a343c3168d071a3a11044dd8993155d262e2718999132626844e58355131526664cc8a9d06aa2af24c9c4e309c2415459484bd165906761758bd109c6135c270925515122a1c5428a750e2617042ed8811102e203c40c87830f9640443d090b114da0c1c1898a63151618e40ce87f9132602c4253840ea4ab495468c823d1975495620192471851494e25d8b9486eb1c541ba4b6389c613848588b6309762d5a923c23b1975436e86d879c9827491c609524f887e4934610524798520804608820302762f52609cc0b1852491c6128459007614841ce87af0e92493c60982b102fa03ea928c58b0b71491e9238c28a49f138c27080cd01a2033c6108c0f0c0210ea926c4e309c24922925c5f520d1492606f8434a48f491c1018bd4a48f08040a38c10a48b0e4c80c4c1b983642a46065243947a490625e8a34a47f1abc0b6832ea3f315e429391f8a47b462482e523b862e08a291cc553244148de03a91f2a46b08c46ad523389ea10a27e1c23b1f8548c6159823b03b1))) (q (q (ReplayFast.packedGroup 6 0x318c02b92208f8b196427584f3172d034e2a0854301a6492c5bd40d381a62e7c3e285430a822f2610187d88f8b28b42a0854309e614fc2b083bf18c641ac02b9221059a320c06b827f0efa1d1c8e8859f827611aa069cb51173e28b427584f109c215845e4846b0a3e0b04069803d15e62bc43e28565097a1ea4402859e979313ac068908e973f15042a18b9f179212925cfc5410a861584220845b173e2dea5e4c5410a86492c21e8b7a973f49342354b97807a42925c3cc83215231625bdc4e318ce42a466f4b2ba0d6318a516c5430a821fee100874e8fb3138c5f990a917b51f16275839a8ea7180c2a085430dd61be42b0868723861b8a3a7c4e3192e42a462d472589c6306a32bc1f904062f6a32ac07f044d147e00684030a3d11ae0068c0b08d6100c628446b801a302c392865708d6315432a80b50f8a148c1c487530f5a1d3c61e87c9807a0e6a3a7c00d0802302a235c65708d51cd6270808107e1195e2bc857b188a2aac618446b88d6003460580b50cae100461e46578cae1c961fb8c448caf148c3e2838b007a0e6c3d287f70bde30cc7d784a107d601e4618820103f2080c61a8c2f0f922f6232ac4e309c2178c2f28c47248a30ca2c1c51d23c915f667e84a11a11147e60983ff182d139e11a84d782fe025a235d24b188d107e26283e389962e6a1e3c725073505d61c2845d16563fb481e400d816a0f1c006817518a1034e27185430a82034a0bac1750406300a0bac2010276329a006c41f001a2aac1e383e3016a05d426b87c5188e07e4617857b00e6148c1008203186a2f6402b846b07163eb43fb820f0bde092c61982d503d511ae2bd80350a461384398880308d6472226bc175083e003405a839109c6138480c8c3309ae0fcc61e44d78f8a00d42918385073615ec3d287af1f5a1fdc3af904704f6400a210c7af0e7202520bac41f001a2aac1e383e3006a02d4291842102e205d2210c41f001a2aac1e383e3006a02d4291842102eb472439c87af040608041cd83f302e9108600683c71556023c124842088d7169c26284cb099a2e6a210caab07c61bcc37584e10da2108454b84bf1521108627084c523222a3220fc00d155602d46188aab040231c4101813b17b90f8e11f823118f10f1e1fa800c87530e748a9809682eb2fbc09d8c9481a733ac8548c6c8167162c114404f8e4210843fb400d811e02d427181a9036200340598c450312107c235804f188242a41e38c2f03fa2f62027cc55187a117428f8037073a1e947d78075011e06a40d88189090a013c1f5857f0afa13d41f387c50f620e24205817501a60ec402683d917b1034e22e851f006e0e743d283a901a61c820bacc55187a117404781a9036206242708a351852024c4de40d38226117428f8037073a1eac3f3880d1792138c26b84e1188e0e4c80c8c3301a605d431b858282eb11e43ec87d50e9e1fec0ba84e709a1013e3e2845d0a3e00dc1ce87ab101a1e943d883891792138c26b84e10942129c6238393203230cc2f287350caa195c3fb857d07c61ff43eb8a2d08ee11e402783ae945b138c5c284bf14591f1627185430a8230bc8548c408e6b17942c1c6170d8230e2235cc55187a117405a86eb0df2138462486870cb2107620e8b9e883f315405a86eb0df20f2c62486870cb2114c3e2841d974a12fc51d40b3801a02cc20e841f0796493437586f909c21a1c2358583094210f45cf45838de61bac2708d0b08a62e7c5d284bd175a0ffc365446b89c23454681844708d5107e00680b3083a49341e584e309c2107c68a8d0b087a160a20fc0b50de61bac27086591a06111c25083ff0d961cd4689441d816a340420f841d0cb6196464c813f19e9107e37586f907961a1a20ecd01249a33c4223841d079633d220ed24d19e2138c1de8b9719b902ce00680b5083e493405983850a4200dc5bd841d19e2340422285e3073a1e943fb84e30a86150463290a919b9107605a8521170e080c20e4b87806e111491b8fdb07391076926841c96f7107c05a924d16f633c42bc85811a1231dc20e924d048a07f4135825318cd2dee006841f016a2dec101813d180d2dee27a800d083e02cc2228037016a14841ce87ab101a04f45bd86170d82080c5f54b7b8cb604fc1018be2816702d46648cdb0166196c09f8c9496a3138c2a1854118c242a466247c980ae0b5412981ea8167336c9268ccd088e128437586f901661f12393c389176a035c393441f801a02d437586f90d0e107c6648cdb19a2196422987c50942493466647c589c22e7a2f5c4a9094e414a20fc6f9001a1bac34380b50bd6107c32d8659194602d409d820317f91b8e2718c692152338a2f5c0b51a2a1be43758687083e197c654813b0406301a2e2c13b07bd160e2508b9b09162e42252c4e318de42a4677441f883e340468a8451249a1384685846b89422e7a20fc6f30dd6138422e8b9f174a12f43678bac8183037414b40b3827e1a22006c0b5189a00340598075011e101c060846b083e111421e8cd1040608045f784a3828e325220fd24b199a03542908037191a107a235c075249612842618ccd01aa1484234c037083f025c39c87af0735107609e8bf8818302cc03a924b018212846668521006e0e743d7873901aa025c0bf8cb281ab08ec65940c1811e101c29b80b300ea492c06a8ccd0a42) (ReplayFast.packedGroup 6 0x2fce1b38fe88f9314bc3e44bef84722f2a5f5c34b21d12f7601e8d2a97b3191c8d54bd58686468a491c1bd21e523e61c2903c8dab090c36a488f8e36431a43bc87711f2242419a888e91f30cdc1a7887490ef23e4491834310ed2f3e2908814979b14bc22f84a2979701cc7d24bc98a560e725d8c5150a263e4c01583b709012e7e06c810c972f193c8b24b878a9a153c3804b7b8bee0af43174b51842648fa3a7c163096910b63538163085a12d237ec6fd0dee138c092848100bb01740dc474585620a7c70947358bf60a5a13fc48b04fd1866198833513fd15de13a82b88a3f167438385d889f302c42e08410894b17dc31444a3807a44f2249c07f045110a638c8686881313848ac43bf83923fea166c311029909fe387918c81ab179413f40d38946034c925849301aa30946818561001a10241f98cf481ab0efc24980d30ac2035421e846709c606a40d882cd14660624076800d09f212841f98c1e859b10f423384e309f212fc5c940d58926492c25185611842003421484930ac2034c9258c21001a0b340bd8033072a18643a787450eb6129406a8bd089f3138c2708467087a2e42249c40101a511ce06891fc81a7128c1df838701a6158427c852108e60034235851f249a124c5a88c251a26340c644803d0bde42d42bb85790e6a33d25a8c4930ac211cc235924d001a13e429083bf16a2303c610924f0bde035c233803d23ed2d46249856108e611ac92684a3077e147c27c8521070e0e9406983df07ee00f41cd87a50276080464d8c9918f6329c2bc91e09657119c8df4a858de606c419644938ac211cc235800d0c323e1c16a849304023042249c3bf094613e42b084730a3e11ac30c8f8705aa4934249852101a60fdc1008c9b194e326401e8467087e15e41ce87a50f623ebc1d8800723e5124e1008ca288e711cc2494a3f857a0a52249c2cd09f21484251849316563222249c4f9059a128c2908a3f1a06034484782b1196911ce30c84f9059a128c1df852100760e743d587df0f5e1d243d287b101da124c2338a8508e6492c6438b2b819e0a8c8474a85836e06a40a6474f81fa03d414d80cd019e1d3c64385f7052a0aac16a8c9a945b12fc4de4493859a0efc06984e309c20ec42498491001203d425f856d17611df6183814c8e9f138c27085f5087513e627c924b199913e627c82cd01a2148c01c8a2d09f2128c60b83bf19a2119c16683f71992138c270877c89f31584235874f027613e2516cfc319591fee2fb862a8f8b1274317477ba48628da251c20109461584235813f0ef5128e3e28201059a1fec3e28203094610045f744a387a6128a3fdc523040600e492587fb07a633346568c1701a23f0a3fdcbf901a22fac7e18bd48f8b08043e2924b0406326c0a38bf88f8b15843e2813f08d600ec29082cd073a1ebc3a482030ff511ce15e86f3036217dc16a82950526006c23947fb828e04fc23580d123a20ac45f547c584021dee10183d917c5195e03f82530445186630c8c690ac2195c235813f0402316a32bc61918d20b343bd87c518c2148484782ab18b6051c32b47d9894248cc91b47c58c320f2c634477b89c6138406880cf18ce491462c476780020e7230cc76718c214843bd8c65077e138c2708451072e1eac406861918ce119c3bec4a11721186627184e10ac20e4c80c924d24963164235861918dd1d9e3b3840118191d9e24281b70352158400680ed0ecd1dee2b083f7181a00345558c57059a1dec630852100760e741fb87af181a1ce403984e718b91dee0768485036e06a43b3c3cf02951c963f490210fe5129615883cf195911ce0f58253065d0b3616684a50e4a11cc3a7c20317dd11ce925844d08e51c96166924b0e4a11642268d03028e080464d4725859a492c2528ccd088633440a384f984023252166c523094a0efc1c380d309c613843928c6119b60adc2278ccd0726406421a906919020334010801b0a0e177c28683f11992080c5f7906b059a3ff413f877b09f2094c2c08c728e4b00e429184a501da138c2708463210a31bc1c99019086a41a464880cd0036141c2ef82a30e4a09fc16681f08e4b47743be459f803648b2252c3cb094a492c23084551a29129622a84491a0510a607681b70352052a1dfc3bf1791106e16a8314877f0f1465783c5077e141425287250a46141c0698561079e331420d803d19d608f41cd87af0ebe07641588428894b0efc28385610a461d3a20dc73519ba0e2463184e309c2091c28f86d50072167c1588c75045e160403c81d90ece1d5c3ae84a50fee1d1c51f80f916f6105c20d8a848e9f00342cf82b1007208ec0bc86e3a40e07622cfc4e309c20334068843b16f510a62b0846b040204ec3a743bf877e129451687fa877f10a46318057036e1be413983bf05ca07c22a1c7770fee0a042bb923a877f10a41df82a30a46033c1ec83cf0dc6331422c908e877f15842cf40d38a7e150c2a080d304061f6421483bf0f8a12921dfc53f0a86150410187d908520efc516c429172d1f1614f8cae8ea70b5414a801b244112962718b86877f1d3c0698541055232ba069c5410a8628b406986e3028e2f22069c5410a862e7c06984a5077e1f145a843bf8a82150c2b08a2d077e11ac09d8bc8877f15042a180d3094a12143a98a2d0a7e03b40db81a902960c0c1df8b2a972f)) (q (ReplayFast.packedGroup 6 0x15b477b527f867a0d24598527d83820de28e6c107031d171e2e3912b01fa09421b3c4df06ce171c8e68250a4f7438c06352798236052293bc7ad0f9149d62248f54a3ff14dc8ff85b8a4e717d4219524fa49e3d8a938c5c123ed49be2fb8298a4db13ec28285b8a4d706b40c552698b6e1b4a933c5870b7106663cd87970f061e1c0cc82d0a4cb072c1c040fd8f961dca069c0d3016903de07e800501ed460657a8ad9133e272c57251078a6214142c386710ae939f61c78e7c94a30cdc5284cf5a03a33d25bbc7130e122dda510c4c909762882605c527181541b610c906c84c3163c1304ceb8e1a33aa878c5c7220d320e3248c82984b1aa461250318d4643c262bc64f18ad31162ae8c4497b304845ec45eb8d5646021c5c4db0bd5013e1c5804e961f0d9c5874cdfa062337a861d0c318c13f9e7f38f18a4c708040fa8e94a4c307d47454e7d8aaa1462210c421073537760fc8e7c8ec336e46ee4207840e1d843cd4db9847a08fc1198db8a4bf07e4927525d825e06e292dc54d0b99496641a90a708b210fc72552579bb608c47584e819e8607e4740525596b6287c25f8b58a4a715b45d251c380ae470a3f2c7e50f51493e7b5844d1ca9491e225846303f2391a91ecdf703f242847b1523b9e9607e474352359cfe07e479552339ec607e47484df79bee07e471d4db59b6a07e46f74dad9b5a07e46f150959a42080c8ba90951b6205e46ffc1f71bfd47d68fa82f305fe2cba2abc55703d948b674081f71b05486e73981f71ad142262c090890fe547ce8f9908484c3155c13052158af215ec7524d4fa42a07fc0fa8d4ea42b35dc0fb8e7aa41f374c1188eaaa40f365c0fc8d4aa26708fc89950a5a14a3a5c0fb8d98a14b080c0fc8d4e94cf299c85251fd83ee3a528fbd1f321cd47d65b882f7163147ce86a9078a3c701e48f151f18632275a8f2cdd904623aba692c22f1a49365622e84451b2936c60fb8db0a3c307fc0fb8e7ca3bb468c1188d42a347348c0fc8d2c94c30bfc17b8a60a21f2cb488787c89edb148c7b64d4d9cf2468c10081f51a99468e8d18d749cf307fc10181f71cf1471e29185290a5e3d828e1c5571ff946ae2ab825b1ff9468e0fc8d449a7b468c69c8d3d089635028d1d1a308c611346ca51a39b26113c6c5519f8bca186a8c9c7a51f5e0faa6a1cd5903f2350a8c8c5e30c3545d68ba8d8503f2351a8bac1f704063a0a8b2cd7303ee39da8acc623085144f610181f71cbd44ce1198d24a24b48d46974ebb9d7608bc79651119f220542880c43f08ae3652879c22f1e89343e3008d0ea1b700e469c50a5a14a288a866c2331aa5431e37886e90da1430e3898992a16b1c5486d90e8a14b2ccc19f8a6ea01b1264806508f847e376a6eecddd04623aca21ad1890869421638a837aa0f31c542ec5069a24a42c282ac7132225414e0e2871709d23f948704a6794ce285c19989e28bab1c542ea50458c461a2281ed0d521cd299e1a5833514cd11de31b8476a0630e3c1c683dea03b407419b834f142d40765a48335149d406610991829fd33fa419b834f14353fa65298335169915de3bf8576937326ac4dc4fe1835606cc0468f908333066418e4fc393720d544ce4b3586922cd2724c6f10dd2467a4d5ce49130e0d0c4d54fb1a11614627d2c33b067a28a24c2c34706622612556c0b1015e2ab2724c337069e261271ec82b231934ae25e8a209a3b38641518ec09a3307142744b35867a2cd2689c5b30a310676387863709160672687c0e90871342608390629a0f041c1654ca9850632a41964c5d80a231724d4c9a906920d3c4c149a9931e0d1c4d44cfd810e339a67cc03d007238e267aca2316660d0c5b94cf1866a2cf2677c62f0d952b7e2fb829495ab2b5456f8b3506762892675c70f0e222dba673c58f0455338e5bb8a2506862cd250ec331068e0d2450e4cdfa08a15541ef4cdd868e0cc450d4ad599aa280419a8ad499ab0d1c1988a1899a30d1c1a48a50998b01f403d81b89977163c1134caf8932458a654c1ab05c930961458c24994f1f2c3cf4c838606320a651c5070a1a173244fc393071e463c44f4c9b9936274c19a8a5499370d1c19889d699330b9417181231ff9325e2c285b8992b07340e882e29923163c32a4c8d8a9a15d2332c7050c161992644ce49087e38f2643c35513b132160e883930c021462455c8a911561462452c8a3114a1462641c287220531ee2fa862e98f306fc4c34c678902319c23d4c758c2a269a638c70f09d131be010801b017931b609382e898d3045423c478586ca18f43c282d298cf048421c4c658506417a631c4b70962059c82e4c618e2613a2614cc290ead1ad635a87f898bb152c1d94c5982da059421c4c57824e0b9a628c2b708c6128a626c05f03e131160318ffc988338ec22e8e549873037414a4c3594b22a0c3068a8098670084053419d833a13a2618c6390ccd30a60688720984b0584196426184c2173260fc6150c262a6207dc0fb0016025a06ac0cf01a9306e00c8226982713fc27d82d52442006c14c4c11a49648f2607c1d12265303611c90789087149c4214bb18c8e2ec2273c07309cd302e01b839a97cf170c5f3420b8682082a603c1c12201128e29784a288e711242394c038a42430a536c0370739298e5368a6297fb149c7dc4bf9846e471a5fbc4bf2325) (ReplayFast.packedGroup 6 0x18c49a393498306101a9a3c38d0726421c0fb81f91a7a0f6c8505343803e142489bc30703e121ae43c8025002e21ac13280a6914b22944b9486b90d64d0c280850f04ca16e2452c4bf12cd21ae9a185990a26140428785090b6e46ac435888f226e228425f88a4a26f024c0e991369a4b3494694486ba68616dc435888f03a621c289bc8d9119a44dc46a5345a68a1314265895ea68b222c25e8886a6831c84493c4cd0996251a390c881098e222a20ccf3f088a3caa089c7210226106423c491d871e0e4c48cc11d093211f2489c741018921e643c8927123a46ac48c84bb122546ae1c88393245d21e648e84bd099624648898878a2c302942034d398892111469c511382c64582467c8810bb3251c238d341119e058c4a0816111fa06ac0aa88592356070c9a1859909b61a6c1b1838f07262534389892b0bb2444c40b880f090a067c3fc847d08e224f2495c5c112554d0e1c68391080d4d06467816111fa251c9a0891310b21c5c04791ab014a227419990fea683233c42c91ab128e058c4a0894d0e26070c04783930806031c39f87ef25fe12f4274895112a61214245913b207e24f28d5c0b11255233e8d5933f119d417e82f86a5057e1b3a99fc1c7020e062a8d5d141014a074c44e4123861219141b682e505c606dc09191ab0e014cf62fe8432a2930c2c8a44ad7838e461250ec34f141d126e5078a1d15ad0b3608e849b05994cee3518438a6734c4c7f790a2a66f0acc98244ad8e0212b49855335860e426a999cfcd03114cc604483f0a65f16142c38700a65b14dc995c5f50c61384e72882a51c254ca615682a91e8d4c9e2da85af0a314c9651c8ba32647132c5d54ce38e321a3a528cce31433294450c834f1695294619a8a50a64331b40748fc4a63f1bdc374868ea63b18743108518a297452c98e8e2908ae38d298ec45908b63cba59cc3551671487e38d921ea6373bfc2208f06a633114c71f53178c8611fa98ac03b073510c61c783b5024211fc2188518a377110c8dd520b8632482c1085313823a190c24d847ea6233f5c3e44ac385ee2b0a638c1c318e14c3e08d8c4c98db193c6365279839649e28ccc33d04ea45ac8cc915ca5bf4b7c854530da5fe09ba985c5f908714ae695c87b6a61314ec3185307854a0acc15b8e10a60b4c1415182b11db14c1671a829f1c2d4a5e3229296a607122433353018506428a874c33521d13e7611b85a71f3a40da97fc71d25a5471627e850d0c61283e8e28a1d1f4a283a26bc07509ad2fe65fc829f1f5a1d5c8014b2980762ca297ec0d3254144b6271912ca5f717ec14c431b82ae0c6a959c2591ff948c62969230a45714bc536419580824aca065c25324561b52062c0c5032a032a948c70d0f361e7441188132522199a0d3c1a7036a052a865c0b1219613e297cc6a520554bde936905aa5eb13ec2838630983707b40f5850518354bce38e83bea5e3058c81889ed07fa0632977c2ff2161443688680c8a5db170c4c9c7131326466a64cc5050a1a0a5c64c4dbf845e36fa975c1cf04914ba696782c4a5cf14bc2918f02a5cb141427e8574a5c714242808574a5c3142c2818574a50f073c94352df9f8a3e3296ecb97188a315a96dc2fb0692183415c4f679616061a7abc03302f2025a727c36b06da0aec1484c899912393c7ae844d1ecd3226644845908863d5a964c6232591454e8a98398a5b301cc3905155a2aa205296bc5531fe51e2e29885b88aef15dc3c54fe5a3363f9484252cb8bea40fa0b5c16b25954b560e3814a906f20dc3624c379956117c61b45898d4e162425b46af8f620eaa0b6c16d0d5e0cb2969c31320ad20de41b87a106f14b464158662a59f140c28a86288b130e4429b8588a59b0c4c13752cb82ce00aa964c71906221a2a882c16d22091a9e35386ab0a31464629684470d820acc8c852c789be13645be52c584a6311295fc4df09b64afa961d2b702f61f043f384d08b13162428c52c18f66476a7edc037256e3f6c1cd47e3a5761f8c95e5025a04a32aa7fbc24b04d509061208ff6a57f1ed43d887bf0f4a0f9c001839aa56f137c26d92b6a57b136c26c86bd099d4aee26f84db0af20f928edc4df09ba476a95cc7df09214ade03a83e6a56b136c26e80d108491f8e7d787e2a567037c0154fb1871a0e847d852b1809a0eb2957c57907d54ab624d928c8b8f02dc2e352ab86da19143804f759eea07ca954c64b09014a9e2fd8292a37b14b48de52a5a54a254c4be861311bd4a9663a89510c1a233a63ac60b18e917e62fe85f90e01120e32387010bfa120a951c55303e14a862f985f10e0138f60e087111c7a0dea834c71720d14a7e38a9069838a41a294ec6410c7e1462689c5ad1a254a6e38e830f077d0b460e082d088973c4c78e844b1e014a660e080b10e2a17048625297861620f2168d0e3019109de13b82d0a40715c494b4c678d461a7c37784970852188463383b5200d466e389919a84ff1c3c17d920304fd4a5e2b99006a52b1c64365476d8ada1c340578feb0eda2fca949c70d23361fb43f7882310261984948c6df0bb54a3e30e8428a51b190c24045598ab21c02677c4fd0a1a33ba945d03b03114a26222845d1ed5493e08280ff06de42b40dc815f160933be3508ceea143493c8508c40a50f07341315285838247da88cd11905d14a0e12d8d4ca503)))) (q (q (q (ReplayFast.packedGroup 6 0x56c4b9815b12a60e9c205c4bb12cd0e9e0ad8383222622421c1c15b124e0e0c4a9438d866a0de21c1c4c912e5056e8d5815a83270e341c885b722c1056e0ad894d12d612ec4b1415b92ee237c0ad895f126213641d383630b82064c80887f90d261a5c34c8382871f132444343838b821acc1c7801f1a321fd43d087ef102607141c1837920aa176c19985630ad21cb21c7c5c510f222ec4dd80b721ca22820c9c01f0fd6466c42e415b92ee0d8c46f801f071e0e4c26d869b02b62164435894711361fe43fe873b0f2e203c3eb8795126a239c478918f12ae105423b84c3095611e4205888b021e064c43088ed10f2421443882eb05f60f6468488d491db44dc54248e789b625dc44d88df10d61ff43eb8947003e239c474c91d12ad239e20a8c6890b325dc47384bb10b1239e34d84db06c6237c00f919b0fd623a431b84bb11cd23a600f919b0fd6136c46f838f072612ec49e918f11d218e4473c92b0ff10e9e1c783930c6e18e41d348df92de254446f84bb12c9237e4a8896f2356131c4be486b871e0e4c31b863910d5220e194832b0342145e3728ffa8a1302940c743a792aa463c476401f890a145c1d3801f0a1225ca00fc3a7128e007c44591ab0fd3130c4af4509803e4d021d3c509090e007c1d388808f171a9436743a7897e142424383a68a1324f44ab801f0992220a00fd1130f16007c4aa893d0976255a00fd11302e21fa408388cf090a0e341c9848712be235420a801f06164a5c85585c505f23e2200fc01f0a1223c40f882ef090a0e341c984511f123a2409d81f71b151fa6889838d07261764243845112be105422a8e368f1705c43f4878b119d236621e8e3691934c6c22b843f1e2d0a062f78280914b071c0c381ab02991e9e24a83998f4e0e6244fc95f220a241244ec7150bb5226e2e0893490e30e341c791570bb5215618882c48fd324f44ad848d12ad1e2e243848912dd1e2618386328ef323fc88289548a2f0e3c1c992188a271e245ea450183621c0224dc03d0a5e48445da447185d6426a226c22d04e10b8e32282e28503035c18c82810ef240da215c1610651105e26e84db08550e9e4a091ab22264d044a940519ea6112471c404f85660ac47284029943a126a00bc04f071a014479487c90f5e1ea43af8805074e105c1c98f3d07223cdc1c68f290a2600a42808017021a18c471786b3089a2ff444e85b71e89105e1c98f3d071a3ca40b88445119d0e9e1c68f29165a21547a382ad0fd23bd409d8e2e80a30144027839107260e9c438841711be0d0c46491051149105e8d588d1097e23521d3c05105620acc154804f0a2600a428083a70e8a3884728862f06160a521d3c029002e0432028c855071a0e441d380511ea21f243d7875f165a0aa41588f0f0276390a1d3c855071a0e4c7a987c90f5e1d7c59682a905623c4c09d8e4480a30e341c891130942228405284070b6e257c4b384c708e1013e027829b221d013e027850f071a014429485230a5a3d747ad8f5f0f16188c971405187260e347a983911ea20e3c7a7838300a23a2c28b90ab04a6227c1258eb711360e9c8448417113901461c6885503f20142027c38d05362154027875711b2076467c813b1e02080402848d9871a2154291805187b63d6a027c38d07223d4446c85091f5a013c29485230a5a3d747ad8f5f048e09146f08eb71fe601d41078f01049642ac930404f871a0e447a888d907263d4c1c78f4f0706013c8558e8b24c2152c78087f70bc617bc7af82bd1db9013e7d78fad11b2092c3f98eb704a6090c7458de100a2152c01a8075009e0faa46cc5790b023d741228eb6919b080c8fe48bd8a4e205245acfd7073921f637786e50d1521561c7838d07be21f41c7838d07be21544b587171a321fd43d090b105d6438497187e105f223d446c864522063e0c96482831431215642a871512ee4bfc43c485590aa218445a8861071e0e341ef8561126a4a640ff89ca916b0e3c1c683df0ac2171443c88bd0b8602bc2ed880f20222fcc7ea88f090ab0e3c1c683df0e26215468c887d90f24bfc97148558e260e3c1c683df0ac21fbc40985db0b82170c3fa87a110aa22d40e185c5210a4b8c17582f905e6233447386451f064b2443e89231275464e03c858123254d361b88270a69739442268f68a4b3121492c53458386031a452d345114a22429a4d30726094d1e38690c5816217042b690c4a54b0b740f85137860e23c27bdc1cb060e0e026d8c2031b6121ae478918f12ad21260d08ffa8b8b17144308859099212ec424911310b9171643c85c510d525de7bd896f0e2625da7bdc70d0e1e25aa44ad0a50d8645d22e2c5c5150a09942898029003e140428483bf0dce1b9438e8629112a094c0f891832206341c14b48958dce20f40b888cf0a261404314934725c6041c28985010c5200a495282951ef63ddc44a88c911be0d0491d4a8583920e022e2c265150a0c4c00f850925c644dc0e480250a1e17140c7818b035a058411482630de24d0e201902a8b8b0e341c785c49f1f3e041314a8584ca07241b78513004a143c9a1830726920584827818b0c662a1419490b702563e3a9a4c313071a0724014851305324d240c5838f25c6171609f85c4a693140428785b90a260e341c8934b253618a49a482c8a697140428785b902e2233c289838d0722) (ReplayFast.packedGroup 6 0xf1434d438b90f6239c490401589b207341d385490386005448680b1123e1c4c2e0889110b6019c1e290c5202e248439d929710c61f1c471891521de0d9408a863d07c21cbc3fc838b02aa1a4c25b891691234b841e1887b90c62454243891090c70474956485b839a45d234dc90d0e26070c24283df074a13e43e687c70e86203c8764015802a4bfc4ba848d1291005600a85490e26184c0e1869b04ca073444c885b22ea019c86292ff1151216e18992e08d371c4c30981c30a2a140c28881cd0a16099444c90570e3a15d44558e79218900562818511045a00542dc81cf0ec210042a488450d35214e38985c1204e44fa34dc713038607348ba923500ce4bfc2288929218a253a00ac613039a142c0e7869b002a072442d40158d3608b401181cf002a029c3b0469b8a921c4c0e184850b32100c1fa88530d36233c43d469b8e26136430981d1039a073c215903111f63e047c2892f06c64a1c88c869b0b7623945708639072224e2429c3ff0b32465440b87410f96405c27c8067074a0f7c422d2ff25c115261d3885108da212c2818511039e152442285b90ec121161d3885108da212c38d9057061a074c4264549874e2144236884b0c26214c42284d903a2008c0e6850b039e0054053840308020fdc0e4842b109e218c38985c10a92219442dd02b0da62a143788ff304c645d40d6813b031515261b181d1039a073c34a859d15c23cb479d8ed71d663a142a4852f08a20e5c2c085e9212511b61328612874f0dc438b90e10f3e1e743a0881304e211b41d3808f014a234430981cd21fe03140548067250e45d42dd88578ac2176a1d3c46d06e209c430981c5074e02a494385bb112247da1d3c46d06e209c4870879f0f960e9c42990ef07c2215c26384bb0992219442d9031108d0e9e11690e10f3a204c3cf87410f36208c38b81c50a06073428581cf21fe032487688e10aea24e489e82ff0ada0e9c2eb86df0b7a2fbc3318fad10061c8a470c06721c21e7440987170c2607340e790eb0b76098c470848503664a344968487125111b6870879f0e821e5c38b81c506c2121430981cd039e24dc43180b1202e019c23685bb04c606cc47088ed11d22562476c503039a142c946857522e923a6243894891c307341e1917488db184c49b87cb090a13640e681cf0822103c1d283e111d2098c0d688e10dde1a4c8b187f908da2562470c4b711c22582474c3e1074a121437b86f122c62564237846d033e0e2c0aa84b712c123464688846918322ec46048e7891a2442470c4bb1291237e0e681cf1c9202947c748d581620b42468c4c910ad233e264892888e307440e688cf066a11c443d48cf83a2073447d8471a27e1cfc3ce90b108e2221a465c851109e0cd442348859cf607e478f45d58baa43541ba487f90fe2574465888890ff233c44284bb10fd233e25f84c9127d232e26189429187070484248c191320ccc47d48a7914e247c1998906917f0bfc2b683a6917707440e78329065606b43789286916f36c48d1488785e6221a459c1b304c522c646588db066e231a457c1c124e1228619b927c913f166412448918b324baa07cc0f903011f1628a85030f89184e13781d1039a184c99a88b08c274bfc309486d8e0e1674362461390da230430982f7117e4b84940486d861a22bc45f88911166230413a861303a215b49708ed48c27184c44888b30a2a0744281886d113e22bc45f92ff060e230497088b10ada09d43178ee8913f0c34436c8911166074444f88af058a223c461834310da4a6c967489f912222cc19d833d10da2a14461461383a2180c3098f77058a22ba309c613061a22ba309d2ff116e184c460489183a2073c448832903420cac372830d1ff522460e881cf0856145428188af213e0ca419588c303421b947fd8891113e18c40e89304913f230c448886d115e0d5428a8503039a04ec97f862b11373a1c0fb8d88912322bc30683131181222e0e881cf213d221e47090e910e522062e4826290f30c4c186862c90e315b442e486b86020efa424c6ef0dce212419648618e1e30c232ac5930ca921760e288598b820e9a33ac25304d119ae33586750e011e5601d8794906b1bdc37486868fd319042af479593160e723bcd0a7106a49649a54721834a49aa2ecc71705a11716319832c8ad30a948de45638062210a287c45308a210f47ac44ab898613342648bbe88f30d0c5714477837e06f40dd89b48817102c1a483471479102e57c834f13f50e9e38a899887273c6c1198ea687230c4c5424025862609c200fd0cd1aed005e00f8025093a005c1168391003e005c116826a87234d342e2438f8e32411213fc1a31ff5064e899912482b71bc43674025872246ac0ad838f0bb2009448284bb120100961c783910bb2064c46f801f004a143c5018161044e171413f886111d24cfc46a861305f638f213fc391071e064c012850f1406089c2e281c502c217648d5815b11be12ec48e933f08ee2344309827e871f0e448d5838f1282220425f8946871f0e4c25d838e87271fa44454391881625cc20583a702b60e441c984c1113d11de1c883930ef1102e1d384c7074e0e4c1c8815b1216441420543a792a60e4c1c8815b11fa44144a084bd128d0e0e37786ce82b70e9c1c1872102b50e9e0ad9113074e251c260895e874f0e0c46784c702b7)) (q (ReplayFast.packedGroup 6 0x21e447f457d836206a40c6818b014a240c20a84e30afa12f443581d315f121ae0d8933e8b8b1fbc39f93448afb1bcc37581b109c22e841a9834d06822bc45ac85c5167d138e92684e1196610041fb8403195a32c465f844509422e8453d859d173910560d881a9031a0294270857d082a21ac20083f7195a2404658441589c613845438a8d082a29f2435c9030afa241c0d481b103161bcc1a9834d068221ac25084c112162d04555918290d71bcc37581b109c22c045b38b470b8b21ac1df8c250b8915f648181a90362062c926818d014a32cc48483f7080615f4361823d152d242637584e1151a2efc1a9834d0d822c045b389091a15242e0d881a9031a029453e818b0dd632c43608353069a34045798b5b12130b041df490789c613845dc8bbf082a2e9a482c9bd098e273a481c1a90362063437986eb151124062508445173523fe65a82b31a2923f61858645252e1a3c2a990f71ffa053c7c18fe291f710e42fa869f0d9d175617f856d0ba9212631e8c6884ff0c044248ca905ca1b9413f48f78b5616c445848f5810e050492e46258c4a187c28c447ba3261f22090c47b024211f2479cc9f220923c64ff84c5160123be7df83f091db48247cf91d891d721ec0a548e98a6618c202ec06100b9239e2b985710a311b16383860d05f61b1488a837491cb024c87f45958116165411348e382c223860e3818a91bf071c83d818691b70a5c7bb48d783b6419c2a980d28aef15dc8b548d384ca44d2465ce9b04663b5a10dc8cb0436485c28c447b88f62e5c323829491a3142c2a9855100ca00aa2acc6a30d9915562aa8558802f005c98e48cf802e4c9a465c0171a25065600b81948b13005c2c446a7802e1a9a0b5c01702d5231e00b8f66918b005c58548c1802e480a45dc01718cd22c600b929c915b005c92748ab802e4422454c0172221229e00b8fe09147005c80d48a1802e465a44ec0171609226600b8fde912f005c8254893802e303a02ac01700a920ee00b883a9123005c7e34825802e2092446c017203d064600b81909113005c8034887802e3eda08fc017023d21ee00b8f9090ef005c7c9402b802e00aa28cc0170a3121d635e85a48ad317942b448738ada4a42438c1f91c4521be89e8d4290cb39640fc8ea88a0306bc280485f8e16228242dc2ff10e1126e222849a90af170c44e402986e200a2091c71d024521468dc92fc84ef07147f24111822209da427c7171a31213601a923090970c1c93c4847848a45f231fc63f251d211638b8b768fc3037472747c5802e092c00a90ac8f0b13743c242e38bea3042013c3311f49007600a801d0496009c17181c90e3644d41354709a5fe269a288c76d134d0076288801c8d371a4c36846138d4640aa288c2e3004e26ec351887e88e305fc063446d82360ba21d3c5811f390e2e01b91c8804f009c171c015049609ba013c02710ca25e497f801512f61db428888f6804f009c17185030a160e2c0e881cf10b611b446b833d06aa241c215888c85c7009c00e82e308e2211442d846d074d1526052851e88e300542e18709039a02bc0e184cb097a11c4047911d018e16643a08895102e215a238c015015e073c1248599161e11c428f851110e5147e0e48af688e314444754027a5fe009c28892e10a061454315851f08e2213228fc1d1039a3ddc09d9337260e48ea238c01511ae11c44d3451183a2073499a44718eda23121d3c1d1039e213419e8355109e10ac42342e392e20b8c1d388d308db4bfc01343a783a2073c19e8355120610ac44442e3839a25a417192ff12da4b842b68e8285c700540e881cd03ba4cd4477401d9fee00562818511039a073c309801512660074171891b12d21704132885f11460e9c4b885b90b3a147c3b08e85102e023c0fb8912874f0054171891b24ca184c00a82e312360994451830d03a6234a1c5d2ff0ae90b8e00e80151266217c0e089690e2a439c3cf879d0e820e9a00ec0150c2622ec481801d12360ccc19b8335114625c446f8888803b4bfc00e401587164bfc30988bb0716005423687171a321fd43d081d1039a42c43f082eb05f20b8c2a488f30586041c443446d802a214448681c3123e1c4c8cd87ef0e7e0e9e40990ec871700541c583a725c200540e681c50e2e13a43fa87a121620bac93183d91a990e9e428890d12421c3c63887ef1026433c48f438b802a0734970801d10b60f64740401d8c2611b445d8027074e11c400e8a850f8a04fc85f86d2804f0744013401583a2121400a838b003a4bfc013c30d111e4ba200ec61308da22ec28a8503074e1c6c23881c9077e4bc496992e1003a18bc369401d8c261454013801d08060ffc7c0818f250e04ec37b8cdf087240fa238c4710d36225c1a888748d370ce419d886688e3224c463833f10dd0e9e1d38893118e0d0446d43a7874e0cf41a98896874f22b419c8908871700541c584710c2622ec34d8ad50c2622ec46f83a7166a25e234dc6131176229a238c01508e20e2c14d86131176229c48383a7066a22322a4c2f3118911c648f838b8c26005445d838b10a2232c427833306620e9c425438b802a0e2c2a486131176230447d847106620e9a2a4c5c104e2070c30988bb039e11c405283a704920be42cc91f288e321dc23885b7011e4baa1d3c6131176029446f91cd11610e2e448838b077a) (ReplayFast.packedGroup 6 0x8cc6db4c73864e1402634c54f0ca1319e03288c498b724742fd82c886a70d141a8835314512f663249102929b06cc0d2894d07ba05324b7c96f007e053a48dc1cb06d23f54819891a816b118c05a4bb1810e08a2218cbb108622f62356c6ad0d52239a62ac531184131263868666988f2474317491b8aa6246a61ec6f70dd21a2a617c8b10d0d30962658d2a984324b42dc4c1781c2258a608c92d0d61303e00683ba8cb7379c32d8dea97e7024c5004be3804202f25edc05f03d52efe38c8914973f04640324b8b8606440a5c3c90703e12dde0e588fc968f327c0904b3588be24e2325d12d0c961462178c2f116e12ca62868228964b13045b34b0f92124172585cdcf0cb23742582c45f08c23c1a57bcba5175a132c51d4aef94a6131c52646498c9a192428c4ae18d4e2b5e0b584b6957b08a428682988b2316443804abb8cda19dc380492f838e24ba555c5fb0c6505260d281b3128e052250eca1d15563d2c32e8f429557196c32f8f469523114422f8e2e8d1322c43444a89825a04e40dc4a1d9df63bdc32c8ef4871f2874377838e94f701f40534a67870e0e247984a638ab64a92519c45d1e95262e4c585b885bf46e42fd82df125a146250ec6232529286637786e50d112856144802a939f1a0484b49bd838e1ffa4cccefb056e38624c5c8b1111925f6364891c92f70504097891e92f3050409781b883e7241c0f94977918a06e24bac0dd005525ce29d932a92e306b40d980ea92df0074053896d90f63fd2178c2f1163125ae0b584b492d31a9c25840fb80661d1c39b80fa92cf14a42968e56891f21dc23e40898fbe123a042c089010a24424b2c2b71e8d258e2fd829492c316441f84207840e0dea4afc6a7096d2576193822a92b71a8c0b744738bc611ca4acc23d12af08ec6f4495582d60fbc04649539c260adc1518ee492a305a44a7c165005525360d2910a91fb0db408d81b88b930c2c322849d0e32338c34585710ae6005c44685c911f9252691f8d0e928f040408487c492870c0c684427f850609fa4a0c451092124fe44b893d8f8a098a2cac2530b29017e02f805b03710a9e07486012439035615380d49277244c0c181b8927324e4725845d1c6d24e622284471c7d24de04381b8904b14c44129266926b14dc8e285b880bb0f141ec8480801b003402e4555801a155247ac00d11e919ae006866a92630034953492f801a4cca496c00d265d12b600684ac925700349854929801a2b5a2d4c00d0b51249e00692289243003497d4435801a10d2241c00d09051cd60068734915b0034456491f801a33122fcc00d0bf1247600692a0923700347ba4917801a441a48ac00d2555244e0068b9e922300347e6490d801a2e1a2fdc00d0bf5242e00691849133003444c4909801a462202ac00d00a9241e00690668ce30034338488d801a2232482c00d1f81240e0068fce920300347dd4887801a221a06cc00d01b11c060068700837300340dc48ff82c6450246bc00d039a1b1c36485ab20ce14622a5c54b0fed21fe246848915f521ae579848b15dd1f6612982488dff13fc2ba46f98a0e18ba379c02104511bae29991430a0e15d230dc239157513d6020810c89c342cc0f844d79f5e1f3c3ec446b91e2132c25e89fc883f08cc9044415a3de135a1e8c253048609aa0dbc4670a3506a629682a5233d034e30d84f51f4502d65948fca801b0f4400680d303f202d2006c3d1036e06a41ed800d0cf621ac8a182c108d500361ed83d1036e06a48da84e1001a105437581a91ff6495420f81db0df206dc17383db0d9607dc5f146cb85fe2c9220fc3db07a21bfc37986eb083e2f6c46b8ff307a214cc84b83d1036e06a48da441f87a206dc0d4841f236a107c1e8853309c2105443f86ff0de606dc37581a90df241dc8bc82e50d96235c0f8800f00320f5c45446cb83fe316a20fc3d10cf6107c37986eb0a6621ac31786d105821bfc82d88d70d9630ba435c3d10a0e3fca365c1b7035203b4235c3d702950ff651b81b19466122c51d400d8de6107c37586d107a2492c1fe886b083e0f4492583fd196616dc29b84150de61bac0d481b108be11446238d03027e3fec23586cb20be0cb47b89179001a3082365c4e114ce12ec2648a2113c20ccc50a446b8dd606a420f83d124960ff422f8c4708a2340c09f8ffb0b6e32cc2d584150de606c4270802101ba0cb41148a6718ee12ec264822f13c10ff61ff8449088a0ff420f85b7082a13846568cc9094211ac2018c1688d708ec0bf89e087fb107c2db83d1082a1bcc0d88aab07fa0fe41978c73195a30f460b8bb3046a05fc8f88c8087a31bac379841f07a21b2a20fc41508d6107c55e446b89c212ac23584bb0982293a235c4e1095629242638a4487a311ac48188ff249a240423083d09203315422f89009207111c222890187fe336a47fcd0b08ba21ae1ff8ccc88d7105437986eb083e1b3c55e441f882a138420f9241146d107e270841e87a321ac2358c5508ba0f4461e486b88a63122006c6790019138e2458bac882b06a40d884e1031a0294481841509c615f42e2ca83097a29ea2bec4c709762a42271c1b1035206340c580a51206105453184e3011e13842be84c70976121c5c58905038602c443588ff0b8a13a247fc70f0e2e2f0494d8b6c90d71bac0d484e1160e0d145b68ffb027e))) (q (q (ReplayFast.packedGroup 6 0x32b465890bc85333cb414c40898f5619640444c4d989a1202804d195201213e2585cb0b1ba9365e0ff8d96a1db2a1413850eb81823dda86cc4f901624362872c07f1977095c65d419383fe064a474c6730cd2223448e88e8a1c34b740f58c4503da049495450cf8e3a09c2866c6bd1aed43166b4823d1aed43067968296a17f4bcc13850bd9b9208fc77c4b4d86760d545a650b3946e2d6c19a8b40a15f42141bd8ceb1785292625584c714913c96569833716192cde7928b3706862de27aec40b1eba2b62856cb3301f7443c07d4e4586922e9a46cc45108aa236271cce39088a3912548ca911e5142ae2288f74a14f11442299232a13f23544e2509b831e2cca028d10f00a1421e2248f529bdb08ec6f64fc1a11e3d227dec50d1f792cce8438fc123f62d824accb33067a2dca430c861047e2562737ca510ada3fa2700c1f91c020a8c7374f27a21e38a42248f26804f009c0148b30a10f47547e04cf1a10e33c484d4f6ba13e3dac2218e54a13f110422d8e469bf7110422d8dfaa13748f484350898abe233a83bc5b704e136e657b856d26491d866dc876091031414835888099e3491c92f481d869e33c230bd23b246a14bc40e86169ea307e47474edd85663ade14f8ee08b672be457984cb13f516b62d685b2903b20743d6839724692246796889085033b747a98f5105023ada6d1c17f02fa368a792cfe9144d375e7978e291d5a1c9479240fb9e4a38a47568dd70fe605ec07d8768a0cf3f840ec4b91973212f45c8505f85622cb282bc4fb21793d1601d90c09e5b03847a24b359e5a1af479749399272118459a50558a6e24b436385b892c31a8c4b08406a0972b7c2fb8b1b81ca038458d8292a08b2b9446a899ea0370ab42514fbb83ca233a620cc4120363eea739c71b1ce540de651891c8b2316342c850279fe61c6c363890ca03f2bcc57a929f15b12e1e48a8b8686970d5c1a58ae28bbb164c2c78aba890717742414fe1807a3f8280dc45f1881405638c86ce985f128c78186591e0d16ce2d98c2ea00f0c848d882989feb19144504fe58c9a43da7f0c0350072368a7efc1611e613f3e37786e50d0d3f368f3816d15391bfe28386fe9f9711147b44fc7a21e3ca2617c719185d3f065098a3d066e287a7dfd0af05893ef627f85b89f7711847b14fb783764d1a7d2d10f1ee938567d282b1053e38527d2ced5054638c27adc4a31eb53e863f98fa123b1326e4e98a5f06862952643c2b3221d246e87c891a8b930db42e448d78b62235a472c34b11c9305e34f933a918f007446348ad838e22b2199c33319350d4e1a98c8686670d1419941b5836a305a7d1c55d2029107e294841e9177230445d461b806e186a145c6a9051528fe2fb8a3e9287046c4a1478b8e361e2a6f0c5ff1bc13e7e00e85189f3b00c48aa45d38e1a174a7c9c70d219d0e261c49088992b071c94549178b0a245a451c1d11145228664a88a09f230ac41598e2692df007403f8fbd113a25ba7bacf7508aa4c627bacf5f08c238e2365c6cb162e0bdc5af48f5810623d27b3c30310793d667b38f7506920d3c4ff411f85ca325408f4b3588922cd47ac4f8f8a0a00647fe4f7595ba0d545114f67949e2dcc1a38b0c9ebb2d841aa8a1e915732544554f4f802e1a2a7a2c0e503710a2e145832a940f289c17b8a06942f04040a64619942e186456e833b1665186630c834715a5285e5118619142d3cee14483289e6f1d1471782a31da529d65d38b41066e2d6a1bbc70b14ea0dda382c7050c1a198a23cc47915992ce60138b389e63021c1154e758c6e4c0a325c64b0e01398652f8e7514ad321e7308c8714e530be4588c2f0d8e1c0275ec2fd1cf629c2759c5f505913a262518f289823058c6084e83923a450a73dc2f905fe269a73ccc451a9939d61a789d29ce71a8c38048cd919a481a608c1af0a0205846084e6186920d1c4f44e59a21e35ea727c1ff03ea351a709ce131c6f08040ff8d849c273bdc1018d689517384c10081f51d052a1e69b81f71be929e653c8a8b152a12245434a8b9c6e121c5454a79950229e453e4a65821204040154a6194c229c41798a649c873d946b546918d223c626a5c1ff03ea352a71ec1ed120f46e44834e37891a29e62458a78951b13045464e139ce607e477b4deb82d612ca6f3c2311aa9288651092549b6306ac046811e9b5f08ec6f381f91b5d0d361a989f7069a281219fc33f13ed08d68ba91dd227a08d46d84de9886e1de26f0c32501ca0a62199c333069627d26eccdc904623a826dfc36d023e00ac0dc80e505d136ee8f2823b045e36ea6adc5371a850d9e05b83668adf2fdc2658ba0878f14841e3856e97170a0c5c54d43923a18a2241c48325521462695ce7503f23c0a68cc1f51d31345672e81f91d712c6e1b581b895872c6c5614d13847a08cc7584d0b808a244a524c4bb14910186030811d07753426119823d1cb533366668d5a9a073a841198ef89a0308cc11e8d5499f30a6c31647618ec208ec6df495992b2376266dc4fb0a0e18a2666c22f1b0d33268798ebc98d321dc08f8c68998b3aac1178ef8997f39841178e84996b21ec01580d90299255e2c9870090c3255c7a2482b90562182659cd27047e35da658c23b1ba532b611e823f1b9132060e7812b01b2011c0dc8065010e00aa561c9a705fe2b0a63bd20f047e) (ReplayFast.packedGroup 6 0x2b145798a9b15ea267c0ee871317cd153e132837f06fa0da405c8247045a16dc18392ff0a9e269c8968c110c1a310437f905b20fa3e9443590612265310685388cc98230c1c97f89a7225a04fc0c78c110ada0f5c6204c11961228042658b108a9f4bfc18385b50b6e09941bf837d06d202e412282471a42153c3068c110dfe416c646907d036a37a414790610a1d30468538e628c1b07b45ed81eb0aae156c283903b18223f8a2a7c247048a02e41b4837d06fe09942db830725fe34842da8ebf20b21bfc82d8c8d0a9e41f40da828f09c637c488a8af706aa183444d41b5987206d40a54ebf848e091405c836906fa0dfc13285b7060e4bfc690884d188a0f7a731c28f1b6a2332690c485027e063c9a489491b6a24e488a8d21175a0d5454382b703ee3a1a6f8cc110319375e91f8fee9b7317ec467484d909a45d25d6cba7138a2ae45d68bab0ada4bb26dac1ed17b6340e6f08906963748fc8b84ae1a1aa175a463c293194624c2426c2b303aa075c91983970f5e1ce46da84e71cc607e475f435fa21e48cc91a8dad109a1b040bf875b0f220d7a448c00b1ead21164638e1511222112463ce15106b0ac441a4891854607e4733484583f237d241ac29f0f4f07e46f846fb993e4d22343d10f1ebd185e01a82a51d363b448a991c8851f0a3c168c2b3053e3b92147cf47054a3b4a0b4c6ef0dee1bec32540fb96360a5205cc0fb0606091c11683d9078a0f6c5cb82d104de04ec037830b028201b446385b707ea18b405c886b1f4a185a05cc5b70c5a091c4638b97048a08b49a48de908361a1c271828f017202340b48b33222d0a3e00e85b50b5e19240158dbf051e097484446878c5a4442168c30701f70914123822d07b20f6c892826f027604bc037814100da092c46390770b6a0fd4168829b062203ec31491d320721a1c85640fb8536231c1b7824b003a08b41648fa50c2e03ec59b8a150512378468146179b723d6a168c3c5224a01bc0a0806d02760bac18a8863048e231c1ed83c507b2019c00e822d20ee16d41fa85af11620b4430b932d0b661a1e46c80508c2f1a1c7d28703208a2b62168c5b520ee091c463826f00ce007412282d1265a4bd4906906b15c240e42fb8ebd11b2185c8828ba68c2f211430b84cb143e262446a8a2a8c2f2d8484f8b8085a3091c463836f00ce3f3c9a48de905a241ac12c850711210b4600e85b50b5e22c43438703106a3f3c83b865304960914123822d04c61fa405481ad119e0cbc2ef80271d020b447f08dd70c2e1e9a168ca1f05a2262230bc4cb0c2d449609d9124a267443c7af8f53888e3d4a892c30d224925264a491cea24b09948d9837f06fa0da41ed83c507b2091c189812f00de01b446391249bd337a49a45125803a08b42db85b50b5e18b42419125134e3e94896ca9b15ea2b143b6899ea24b4d246f491152222138c1aa9117a476183457b5115947628e450489eb0eda26225ccc5550a31138e5cc84e3174d44460278e2f1e8e31447944eb39a1e3acc21c510596422e4c5a0919917353af63a28e809bdf0a0c5c586ef0655282e75e85a292b707b448386a512b5281e27d85050a0e03045ec495ba37207b40f58bdb120e006400d895a8de728dc04989be8cbf164c19186f3124112e635384b88cbb441446f45eb940e0bfc1798a0a885b197432f8dee85eb17ac216851885e30bc44d38add05ea2b1a597d111220d0bc617882ed05f62cba889c87b00c944460839104a217192441e5107820e237a882c09f013242e643d9062926f020c49b41498292098a619c013186541b6050809b10f53fa60968fc3923e445a7dfc0dd0e693e3e50f8b59098a2d826f2d10f1bc93c0e36186c11e4520de38588368d630c8c3584ccd9a0233324d4c9a91f86261a582cb051c3611747134957a382255c2494ebd9fda0e6a6d8c1b31b61340e3e281b8977b13145de4cc5998a08f46814a15a0da285419548c99e06080c6b541fb905e07ec064444b9192112a4e3cd79056e34d24e1c5f9086521fe4e1887f138e12244e84c8b855a0a746b34b37966633d42468b36989b0b1464582ca93932e5c626487f891a121c4e4486b934e21fc4354b379fd22cda757c01b220d1ac62c986b09cfb3cb414a4dd1823a192c24186f7259639f23b1d3290ec5348e97f82709963069485c496f876e01920c9c1931a4d007e00f8270913339ec75e8a5690830f0c032401f83963f540a88119003e1a449518d4a834707d46a4401fa5fe403c00f8a788327080c6e8401f803e072c7ea81510232353460d884107fe10040c9401f879a007c13381cb029e054408c8fd52546068c0d98d23113244146a7401f829e1bfc807801f2286418446481d310d721ac4d341a3a5ca14c41c085b8803f099c0d181cb02a204647ea92a31a9e25bc658801e92df053c0e58151023204244b78cac8347416c2a78531191a4b9481192f704e209ac38d8381121a068c0d290550d4a0b9c131822900423efa6cbd10f1e01352e6a59164999314d484b46918d2208046cb4225999208f41198eae8447094c60d826904fe08947c7822285bf079416f4193832631da60dc2531835442638085550ca1441e00c816f00bd441668481fb1a01348e6a781f503fe08fc69150ff8a42149c78f50f382f203da877c5330ae942f62c78593120932c60fb8d08995b)) (q (ReplayFast.packedGroup 6 0xc52073c0e70055348671482b71e5d33d61b5829097bf3abc7fe48f391e60a4a2ffc2910bfe0cba57ec48b15f92f16889802a969b05ec0bf8e3090572f7c4154a1b969a294c19e8a1a977b2ef45e24c59837e13a2577caf715de13242668bc497c700746908c9497773f8c4898be302192e460c6904f1e61102e20584e88133026404f802a9703026404f81c7113a23aa5b3d0370c5d2d2616a9348964f2b64598833b143d02e632480b894974184924850712bd24fe2558a49127e26349428a4a864b0b5c16c83250a0206e257fcaff164d2d160bf86c11bc92ce61d284f8964f0acc58dcd9b03ee3a6257fc2b3141f080c0fc8d5085d30ba479f49cd89463caa23cc1f91a6100a623c8a0f00522ce223cc02908f2283a457c4cb098a2eec5b38b89115e2732426c4a31b4517362e6870086bf21341af4a919cfe07dc6bd415b8dd2056a1c1c6e7070511b646c909a8657236454842819f8e443c14040b988da0c52013cb27004e2c6c33e866d0cee19ec29b80b9048a16dc97a932d241a0fd481c85f715a200744b483df25be0caa568c36904ca40da195d03f15a2233457f832b22e92bfe8ba8451087a0a7c76d4ad1919a2b44342c68515e52b468ba856f090e2b6c568833715fd2c9e1888b1b804e2c6c592c5b70c592c6e186802705820a6c29b801d048a091c116826f049616dc8e98cdb0c520fd44b49039031e42b47938a4919e910ae2159174960f440421f845703ee3a4a570c2b1056638fa2e6c9070b9928ce6b081f71cd128ae6a481f91b1d25664d88989066a26b23a7c1f71aad185e76882a51e5d153e2ff9182864b06e419290c089cb28e450f8989115e28aa256c6a32679126e5b08bab170222bc4e24483848e4732215c29f0566359c1018ee886ef080c144436d927a09ba174cf391daa126c79542d1a5123d542238f62856b28cc79542899b2a362c2238d92804f02e412282470a9e0a2424182d1056a3044013818f1f0a3e0407680dd0b6e0ba41b686850c1a24a48b3832b06160b5437f917486db3f243a742e984e60bac5ad8ba315e62e9c62c83750f361dfc3c192db174a4c5c5c9915d12b1009e1228483056a304413982d10512153c05c859905d620ac2db802705d2340c1b68b1b1f1e2e44858879b0f06457458f84bd164d0db618582d5036248b2174c02715c10ad616884830512153c00e8245048e08b42cc82eb05d205c40c78f810856071c07f8105031a058c2db86170d0a0a3c19584e51bbe0ad418584ad097a2e741bb8b58856b0c5438f836d09c62e4425e82b48d0b2be425e8af08c2f0bac5ad8ba315e615bc5d38b4117360dd434a87970d0a1e1c5d2916b12b10dde8f986db0c2e0dda195d27f16c20cc45a242e985a2120c144854f003a09142cc82eb10560a3c9a4812b0b6e009c2d791b915c21394174830b160e0cac35488e71f9d2c1e25684cb143e28e45098a09216247cc34a82750dbe0662256cb6117562d1459390b123e609d436f86db03310ba62d785b5003a0c5438f81b10c920ba47e28b970aba12b2570c2eb16b62e8c5d38a3706ea13143cb8b9b0f0e48fc5a0869517aa1a1413a8ba512b30c2c590482b95e627ec26585b715f10b4624182890a9e09141688c110deb143c37a845d1ea51bd62878fcb1ebd0b466da8245048e0b445ef842b038e06340b185b70ade175625d84c7160d0b46168845108a63ada2e9c26304dd15be592895906920cc45a444838512153c05c801d048a091c116859905360c0c18891cd0ba6120c15d8949034e16dc57b85b50b5e175423f81b10add120e2e98247239a0c44181829b0512153c05c801d048a08b42cc82c9025616dc38f8af70b6a16bc2ea856f0362120c599836b0bfa11fa0d8c4e3099606c2241d1b9003a37c4240848320ca45d22eacb5b174630942ea85c116f9193e57090848ba7091c8e6831106060a242a7824505d636d42db86f50992131c5248a2915de283491f8e6f21621234415456f9d122ccc91f856e895b07bc2e9436d86da3f143278b9718da018c0f7802b118a12b40464db59b6a11442298f2e9b6b3d1c22e8f288c1b071c3064d03a6263f1418a447f823a11fc3738df098b339145ad4c2596b628dc1a78ba6964b3c9456e44839f1a46e424086e7090517f691f8d0f0bf90a261228247051204fc0c78939164a30449a48bdf97be132426385b714092f7e4ff84cd0b6e2c322fec32b065217f462c4b258606375c16445d78ada175a527c56d1fd529160b184b2927f2c945b946f599ea48fc2558683949e130452245d38bf2233a144c5b70511102e2b685d285131a0c205854f048e04fc8e682c9048e02e409f80490e3e0f5c144826e8d8b47ac6da42898b6a04fc181801d048a0dbc144825b04b2316c4938d03119d0a2600e917516660a2c144893e8d070c44205456f8ade490a205c54f0172091412386830b6e04fc0c785b3027e063c9a4841b07ae102a342cb5b0d8a2e9a341c4850a9e02e4122824705d61a0c3428145061604fc0c7901f26922f7c36786f10dea1a944984bdfa692102c5ef8db504b609647968962881745d4013c0271eb2102c91f8c2516c1153e186854e9cc7364c0fb8e909b1b36340fb8e8a9be31bbc37b864a9baf0aec4a489389a4306340af889c988318cc14a8117029530466eb8d0e8c1b063c82780c083bb) (q (ReplayFast.packedGroup 6 0x252437a86cb1b2e2bdc61783db02910a2e0ee82cb0202042468382c502d616d42d785b7048a166400e92ff0d1a30f443e826f0ae2239c49e83f9190a0a2c8359033096a0ffc37a836f9666116a0b5c1dd0b6a16dc24e824702d61294161813d020e04e431482452072336c82d91d3003a0fd44b4836f06d209945ef8d4c86df09bc38f836f2506350a20cc84d0832080473743f98b6a16bc45982871f750776287844b04ca16d42d785b7048e08b42cc801d0c5a05ac1fc905b12361bfc83e910b1d3207744d3886b1a960f546a4868705ee182c56543f98896143c2db862d0396091c0b5826506d209142cc801d0a9a053c4cc814d00de01b40d581b3023621ec08e88a717b625540ee843507f233c22a6c3ff0896143c2db862d0396091c0b5826506d200742a680df1b2601bc0368e79021915362db862d0b6a16bc23f893910561bd43b183fd09c62bbc1aa8a1c8a1f112c13283690b6a16bc2db801d0e3a22c428788870d15143e1eb844b003a16bc2da871d116209941b485b7110e1a22225c5b7048e0914137850f164a05ac22585fd20b6408c2a6894d04c517f64cc89a7114a28740148f5d0bfa0ffc3bc444b8a1e091c0b5824504de16d42d7801d119e158482d90230dfe153483e910b04c6418474c8ac3196246041ea844a919f143c123816b048a09bc1b785b50b5e007449c8fe3119e304406e847f021a01041d18cb107be337c96f82628a1f09bc287893f093a053c036806f0b6e0914906932d25ea17dc85181f112e20f6c98f497184c625c449e493f803a091c24e82450b6e16d4137850f12724cb41b7920d25ea3f8c2fb9039214600a40f8897511d216ec2cc801d07ea25a449f845a92eb00a4545450f893a1a34287893b87b6053a287c01d048e127412285b710fa24e42cc893b0ec63ddc60880dd021a01041d190330a1e12d47ae845a92770074123849d105624e60e381051f0a39e403681508d0b05ec3424489891a122452046858546370a2eac28d1aad130634285d5161a13045804887925a14dc97a888681d7231407548f3a1d62662457c4852155222e04390068ef70c147fa425f80b6097a341c3691ce516260e88974886304ec640437789fe10c21afc0451275086e445821a864f14dc2c442df880605ae1ff816a83cb1dec524868282d71264242859903ca0da416f88af05d604fc186830706fe05ac2d88e8b031e0e0c3c58e73138624c449c9349037e269a0b5c49903ca0da40e582df04d622bc09f830d028e0c1c9368fbd25ee0dfc3288c21009204cc1758371090a166400e83c107ea0d7c12a825304ae249c032870102d60c9c817435f831e09ac1af8aef06ee4d2411a81bf04b22c3c2054377982223cc4d6435f831e09ac5e09349182239f41bb825906bd22be00e81e505be09ac93292f7115e072c7fd86e51f7a12641ec83f518c610cc4d64a5384a635324d6c377174122be93281cb09320f641fa818f1f02147c8948ebf14a6041c08280ff115e45fc4d642df83ca072c24c822d0b6e091401382651ff61b9416f829b1a0e0b2c162813d086e12141eb83f50962384c1bb877b168a2eb216fc2df0396009c7fd86e50b6e12141ec83d707ea20ac7bb8c1109620ddc7098bad06aa1dea16fc1cb004e3fec38185b706d212642428599003a14247c0851f2252041409e843507ae319c0ed82df135b0ddc34242df86ee384c5d6833d154a26b45f38b4283cb007483b827104de1c7c2d785b5048a009c1b78e9103ca0b2c162813d128e2a2416f81491bc235341b7825b120e36e20f2c271004e41dc38f826f07b20f5c4678d4d06de096c2fd81e4919f3ddc41541e5803a233c0f28e9910553a4611681c70a12341c827810501fe04f41eb8f81003a0fd44578ac322fe3a425d0c77b17ee0f8e1f18ba09b5f16f42df87f686af013c97b8e8106ae36bc7d24ed3812634a40fb8daa9d7f44a40c6815f01653ade3438fc70d822eb2757c43725ba252216fc2df116535263b18d96977b0a3c6dd4a539a9213fc8304a47977a293452984bd148d36ee6dd82809d33266461c8f7691670a1c32482e7112e22ca749c4cb14f93a4688788c89d17056c64b4e899cde05fc0be8d9e9cff01cc8e49043041d23ee8388fbd0e3623ea1abca5913f60d5c57c4e79918a06325e0ca5f13a6132c52e4bbd977a132c25f8bc09cdf38640bd8dc885bf096c16f4acd81ba2b32734cf791e0d2b3661c854f0521069e0d38acc9c8b223c1384dd9847637626f8c9d913c6279413b897e86ef0ddc168465f8cbe1c0269ecb5f20d22e92607c9fb133e2bd47db8ae4959b40ec1ef91a9181d102e85082031a7906fe57989fb15ea06fc387840a94af0a5414980e520a10cfe1998acd067e295a6d8c0c11872046c4944c6787823e047c28c67031922be6d888af223600aa6cdcd9b211a027c4b6499993723e444cc4de580de375e036802a9b3719741ec88a482d31b9c0b44d95838626726c9ce7907bd052684b8c8d0291358610980c098f3128c77649cd838631e24dcc2ab05520ab471a4419883227324d5c7c504dd126e7968290809f013c24d498f87fe009a4b2c9b9135626bc19a898e915f057c046449b92ca38ba22dc4e5115e126a221c44308b63d026abcf7d0055352692481631495097e12f81ea9a632f8c7c08064891f037c24740b98172) (ReplayFast.packedGroup 6 0x9c4036806f03963fec3728ad7148d038e07184ff0a060fd408e801f078a01b4037805d24321bbc56b8271039641c40a640e387ea014c29c85370a62140c27f801f00da01bc3ea9061086610dc07186d9058e3ddc0e5833f14391f5637a8deb17411d4e0bf811280a714e4090826b04e2100c00f91290a06063c3a9801900a6015c05982630dd20efa3a9c12911590c9619280fa86d313fc27d87528667327c8d29170822727744f187d5090a123424389e713be1a2c98986430226219c38c88bb2592245438089d3193e27541b4836b13b2275c199827518f91f563ea89e48fd71fd43d092ee8fab1fac35987d513ce25fc0e18c610fea1e843f7881310d24bbc2eb856d13b2430c949888f0b7a16fc292872d0c0e274a4b4c56d25251fae4f487d513ce25fc2b692930c1627723eac97f038631843fa87a10faa275497f89d905e637c23eac7130c8a1fac97f897f13b21f5493e47eb82262efc35189dd097627823eac9d912fe27a41a5885f1716275a089c9e30faa276c4bf80b1038625a408980c68fab27943f587d513b91fae4f289e70de21ba42dd86f7093a25fc34782eb062627644ee81c123e6447c34547d592fe15842dd86f713c6070c861848713be0f0c65747c78e26434c7c9411392e2070c4b4901701621c3c2dd8c7122de1fac3e38411074a013463887ed0faa01d401686f710d232bc4ef89dd0c6e025c089873092e312344ee4969816216ec37b873b0e7e1f1c3f7841118e20e942458caf13bd258e48b898a92bb0f3c013494f8bee1462460c8c1252925362bd82108a27144c4914857a07a215a49fc71911ee16ac7a749399b2e23ee116801e8b4f3e5406240e3a0ba4184071814c844f073c43d822684531b0c2d342278452089c3e2892891d70f3409048cf80a602f216ec2dd03d9232e1ff81209167349411d8de6849f413420340fda1e203f412748b18b26089a457c01d110f10a47e788f72529101620286d2909b0b5407d482d85ae185c0dc46b18bf61ac4380482b860e07b2381c117142d0b861708fe522051be63468ce30c610eee636919d07751bb60ff82888d9f42646244501840207fc6c74087810e14042c9895c8d6b1a1c7fe469f98ea307c52f468b8d16132426389e882a714bc0a94063839a018c015468b952e13344f14689862e2eca343c4fb0df11a0e3518c628643021c7968321157918a679683211241185e043832116524302287cf2d0a1d17fe18385fd907a17363738ffa8b6b0c8424d45af8dda453a1a9c29f0566359a1a5c3530695153613a88ca8a3f2bf44d3434b86963982287ce7d19460d42272c1f51d1913860149174835f06bc0d684e089c71bbc372905489c33cb451f44b58bfe3102252c1b91e5a222a23fc5cf0d6911ae7e882d902d910ae1198eac86af2e5c5a3428f851e18cc027434d9dba185a1a5c34b069903ae00e802b01d6029a1a8ccf512c50a2e4968b9882430144012812084cf0c3c138423580f602f2090c121037f0144138412184ce014400e836906fe09ac09081bf0a6e11fc3638307061a0d4409d83df1f1a1554145850d12fa100c6e88257046a29e4466435180a21b1c29b826b003a0d5c270828b0a1a25f42fa85f7080637441fa825706a20ee653c81d310d50d5e29b86f886a33af46dd428b803a16ac28c41bf82420144135837f06fa0da413382eb0b320074183830d080616c40ad83830f161b3c34189310d3e222483e8357027604ac83886f50516408c1e18d31037e0a3c43f8a7907fa0d4476941bf934e21ac0df428ba0fa00741ef83a51f1a0ee445688b7119a45d4215817f134e0a2c4fc8a010e1a40221abc18f26924cf44d3886b0dea06fa090c05123fe01441fa8fbd25ee100c936837d04ce0c1c18684e1024204ec31983df06ae147c75f80ff17c623ec1db8bbd046a29e21abc05125ee099c1be8307061a048409d8fbd0c6649b427083f508060d5c36c88b722ea10ac235817f14090d5e45b9175085605fc4fa89d306822812090c05125ee49b42708403034e063c1ab8067078a22bc2529349193e04840e98a78894b303c4d3447f86d2409c97b426780a20f5c1ec826704d609c416f8537027e0c3443c8b7b0c5e25f412b825b0806063c11a9095108a274a046d03319620232236c92d0b990a2e14589a688b7136426e84df1709112e03688ea886b127431644199b2a2b721fcc1c121c6030a1b7c3292426253a145c9a309162682028c98f00a1077669b8177840638c20b5cdf903ee34ea0a4cf471e7a113c7174051829205ac2da85b703ba0a6c122822d00a2336c31491d3094a416c2f88c83207e0b0c083828b04ca072c7fd81ed0e06166400e83ff07ea0a044b4887f151607945fb817702fe12ac5ce911d15610a2e0ee85b50b6e052402884a50586041c31491d30be6336c13785b50b6e166400e83f512d20a2a028c16b0b5e00740ee81490c4a15c4820907d25fe09bc30f85b70536091c122822d0b320ffc1fa91cd18c649cc14582bf029e01bc0368a1500a22364236841909c901467e3805116650a2e416836f095607920a4c28b03ba0b2c0848d07058a05ac2da85af0b6e0a6c1238245045a00741ff83f5114e05241b4826503963abc0a8847f0dea0f6c75b83fd09c62d1450e84cb174905261ff8d07058a16d42db829b048a08b400e826f07f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38342bd81f91c0604bc3a98e571c6a08f440a8e3f0a6a39444738527078a0174720839b221e282c3d5829b1bd24d242b687df20920a9c72548e7902a00f471f412383ee07fc70181231c4d14d629a8d4104060f5c72a453587b614d472a48698cde4bda3a9c7531a82080c72a886911d6389a434c75303fe35023a9c8690806369c71a818f04761d4a434c3db1caa25744f34815879a2052423c4a111d9205640a83cf1a8120561018e548a6b051c4f3412390d2154c87a81ed00320b5407381231cae211c29a89f51c19048e2a981ed05aa039c87a80191c6a14d440a8123063213f41158e0c90d314d418b8c5304a6096c706892113ea039a29acc530a6a395c48b88688a6b154c2cc88e721ea07b400c82d50246205427e8535045638fc706823307b635044f49349165920562a981ed061615d2091c55303da0b544fc86f1102a15d4091826e902b14d471f859912ce0f6c40a8d4093f316644b383db1a82154c0f682d518a627e429a8e3f102b20543d7875f1c6a08f499b8b2c91cf16641ed8d4118a6092c129825b11ce38342bd802f12ce08cc1068fad0eae076414d89f906d24d224fcc553039a15d4356867091cf094c706825b0496314c49080e713f2094c7068da704b6154c125801518a638d450b88e717f2395a50bc253142b014412449f987b635040178e3505924d241178a55048e395c4b3857b03b24084106492185aa48e4609801b139e24824fac3191c6927a64b382031caa1d743d683cd102b205471f45a98b5219c400f49e78402389a434c5310aa621a4811487784a6092c5f78e0c8dfb063c08940e38056003443b86fd01c5111e7348f79088e3bfa4f2c57b0ec917ae19a85ea93c744ec863888c93c31b9c37786f70321277e121912904ca08aa281c271077e1ba4281457d9e063bec35e8ef884fb15f45468a9682b31a5c13e8158875300dc1d442298a4e08a24eec357086d0dae0e3836a93b700745c049d9814a275e0e3801d244e462c6f2903a93ab071c00e818b031e40ec03e815d007e375a497d0bf003a071c24e8d9a91c74bd4835436b829a229400e906c8107238c041812b1252041407f87c52599020e08280ff093a05841b581c713a6020c488807b1f01020e041849d020e3e0c33f4083838e0dac0b0849d01fe04144e9807f01060864497801e93a7007402a88a88cff058456683288cdf19fc3378c549387080469549ad84e6428a4c5c25724b525fe6bc82a51ab91d3e3a78e5c92eb07e44ba43258bf60c924bac975047e08f46d549759d0a08ec6d9497184760a7c8874963806a08c404a492b92a24142483c1f10a0e0a62460ccdb0589192690b864885bb1bbc373890705b922f637382d906a10e3e028862302160e3a415d041263e2e1a0d2c1a50366053210fc0210022087c49e40e781ce39c40fc8ee903ee24aa3f4d3490945039e41588c100a23bac0738d670fd222f46e3482b918220ac0288eeb01ce359c76c802f04a63a7c2bd8529045a092c3d287af0f523eb43af8805041a076419e841e81cf039c1ed8ee89183039c77488c112570f6c6b348c19182039c7748c8f1056096c0e6855311ce3bac3f48dc704a63a7c119824b12561da43f983f71dc524ae3f48dc70f5a22f645e897091cf14c44b1905a9183239c4608d6691cf039c774882b04a63a7c4738f771dd608cc1ea910f1dc1239e0738ee92192154c82d8271104a048a3f4c0e70fd23ba2075c1391fd1039e495882b04a63a7c12c824b191e25d44c5897f01ce239c6e340e780ae073401f813b025e05044bd80eb01ce06e24bac97513173bac399897e92eb25d44bfc2011d9d239e01a88e692eb20ac132805704a6096412581cd191e04ec097814112ea06e24becfd917dd25d670b80391d3e15ec116806f118a239c6e38ed905920dbc3b28029080a3b82473c52317de1da43d6839b079e3b82415c82b1dd2080c6b381cd21ee13ec8d9850511ce2f623b7c31d0ede20ba4b8c4011dc124ae1018d6691a303fc619482b9056371c4688eeb0aa607b48518cc925ca3b8436a8e9f0466443c7bb88e7860e09ba468c55303da091c82d8825024609a2415d0f91ace1fa63f4882b118307fc76747e991823bac3f487690f5a1f241e68ee0905709bc2a9882a8fd3092c12987e89183154c647905b0a6207fc767891710d30734028826b04b6262a433c3d7003d1fa65f78e9e8ecb1b0c4214733879e04821a1c0730eca1ccc4029047012e0d0c90447e580be4a8a0c8c7010cd6451c0c845dd84a609ba29cc5b7014a14e22d7c89719cd14e60c79269008e029429d8e49079e0f2c1de8539049200743f28019042a39e40e4826e8a7309242d7913b0206007467185dd111a14e412987e88fcb09247c28f8110ce1f9413782c11509219e00e825310d11f968a385388207029408145d38486174a085c01d1181040e081853324d1040e1ed80510492219c0c787e5150a09bc12a821524d215d4375810b02063e1446847e58fca49a2433c5b710cd21a6032889c90cf46e400e88c10492007430e90bd11cd1f9637582c1031d1f565708d208a7309240e38b908a0724f413544ff8fca0e7225bc67d16f510ce8e491392411014e29c812100a50cfe1be80fa858f3a1c1528e6681c7120423e86e70dde12dc49540538b6214dc298868d00a6140c1fa80e3003e) (ReplayFast.packedGroup 6 0x86c5c54111956a2adc45c8997156606741758307061a2a8454d8aa90c720d942b681c309b21c342e088531f264d1c7d9802d1022205c034878310461f2c08886630e0a4374308860700ea129c2bf81df0e560b3c34e419d956e2ad42b689970386072c4f58a9b05fa0674557900d00ce4d1c55449eb911e2ae413584cb097a27ac2a48ab095ef00ac217896a93d344ec34749c3a276157c4f444e59a56270c2724aef83ea080474b4ae19b3a07e46d245b1a37216c24bdd1b912f50b6e8dc82da93d346e44f44979a37225e214cd1b90531241e8dc890693c346e44f0466fa37219ba071d1b901c5274e8dc89d290d346e443449e3a372278a042d1b9010924de8dc8936832346e40c8482ba37220aa3f2d1b90fc920b68dc882c864b46e4192446da37211b2566d1b916cd18a68dc86288b6b46e42da4321a3720c8230bd1b90c2d143e8dc850e959746e4685449ba372126a145d1b905152b0e8dc8d5a918f46e446344a5a372129232fd1b90cbd2af68dc8bba8b5b46e42d64921a372248255dd1b9221123a68dc88e8953b46e48604a89a37242f2543d1b91e59138e8dc84e2939f46e45874591a37216424ded1b9170d10c68dc843092ef46e462d4931a37232d2496d1b91511249e8dc8aba923f46e45ed491da37226f202fd1b900bd235e8dc88d6801b46e40064555a372155247ad1b911e919ae8dc866a922746e44984911a37224b2486d1b9124d1cd68dc8734921346e448f4905a3722472204d1b9081124068dc89128fff46e43ff48bda3722442446d1b912190b8e8dc82e28bf746e42fd484da372242202ad1b900a919c68dc86708ff746e444647e9a372241206cd1b901b11c068dc8700837346e40dc44ab84b6470a1f1c2bf1f3107960f28bf709560f8a3c7c1f11a9917e622f89ce892746e465185f8849f124c127478da37224dc11546b1812627ea0f9c0111f51006e8dc829315be1a9400d8701112e07ca340c0411f3116a68dc85a888d746e409a805486470c8c4c591b90d020aec3388fbf0d4a46e415d80dd117a1f847df846b0d610c8e8dc82bb01ba22f409b878d0fd21fec3c786ff25ca0304191925b0e011fee15d81370f1a1fa41bf86ff1ac209ba3f4d1b9105a4b9485b478fa372084c12b8fbe8f1b1bfc319428da372071c4bb411f80260a3408f435d86d21fea108c319053e14a4361857b06ba1e343c88fad0eb6084400181d88c970ac401c878e8c5746e4480460d848a49420eec29f176d05de3068f988197032c7188027079a38a2065c56103ba009c1e78e28804f05dc69b884d00ae009c719862b047e08cc6d080cb1c0d18ae8dc87e91c6205dc69b884d007a015c0138e330a4e2af4282839b0f4a1ebc3d482011f5e1ce44028e190c56094c47a80cb045646cc6d082d502da192c54e8e2c8c9715e45fe807507d61314891462b8fd238c45438e2b157a080470c80271c66149c01e839b0f4a3eb4887829b0a0e13ec2a081771a6e21341c28e070af6210c35985830c120174315864b07ee0c2c71691b304961fca325ce0702ee34dc4268057004e38cc6d0824917de092c3254abd8fd238c45438e2b0a8205dc69b884d21ee092c1298e07004e38cc2bd803d0fd238c40bb8d37109a015c29383850736443c3d282011f5a160c70c820d244209ec7084aa58a4e32e43f94a8782ee0f1469b484d9bea1fa40fc8e308fd305dc1ed8d368e67149c1cd417782ee46e40338395004e38cc3f483d7157a2a9413582711c0e0df41bf8233150e154c4e6825b1fe6452c39984a30bf60a6c4264abd87ae1fa4555c067003d2a963f4806704d6094c5434a97a3723a0a4e7c45d00b91fa61eb806703fe2a1c70c85531fe6154c116839522961ccc25182d524720a6c0f6801b06d2096c4e783508e670e548a587e8804f2a5c69b80271c6208043998e18952f05dc013c3db07fe2a5c0138e1903fe34da54bc3db07fe04844334a8d84b643d2420c3db10810dbe00e824301460dba438c8711be52a0e11e822f1c15192e32581ea885710ac75d4a6387ae333a508c17d02f6376a19bca31066e284252aca9d080d292622a846108923da2523c1bd2401034e35f852501a5282e186827093f31afc292857b2412200c7d6877713f1281e18c83a693f31794905454b870e152a16dc2db17b510ae11e842a93eb170c128427984f24b624f4c519111224b4368451585aa28fa011c0230a290dde286837686bf46e41af47e18fc22aaa495c01d1255262e2c7898a81d746e407545af839e16ba2ffc1cb0bfd279e0838db0920746e448148bd8dee22f24e6c05b256505960b28f3a835f06840d7488b81ca222a4b3c1c5139925860e38d3092bb42c485748e98a6623a2218c137086125562938a0a924314ec62349178d8e258228ac01912a90dde28a837691d746e47e1450b8a16281a473c8d91c7121de00e81c71cf120560238f968ea7393c90d464b861209a22d8c5b11112192a345c1130d163a4c541430f861e09ba29ac243216d11a653282ca8247269c17b8ac681eb11a400580f480bb01740918e5480bb1d4c72b88151c7e01746d3823f221e080c10081f91a82389c7018535169246ca29ac8151c7e239c3a98e570a4e01746d3839b0f4a3eb443b405d80ba048e1ed81231a81017672a89e70ea6395c1018d4103f2380c02b83d114c6)) (q (ReplayFast.packedGroup 6 0x1eac1d583ad09d61d9a05ac445016a1e943d887cf132e476c95a8168816b136c26e80b5084a108c00284ef073902d63e887b3132e02d48ed816982d2476c0e883dd027a312a0e8c3d708a502d63e887b3132e02d40b483d907ae2ffa0cbc403002d05a65fd83db1a1904c600484ef116a0eb200bc13108aa05a400b839509be136451792c702fe30da0b4c18f002f05a40188197002e11541ca84df09b22df45c78407265a13340838a2e8333136426f8b7d02c6133451741698062065c2fa90610f72005c22a83950d46435c0d584070a6e1b242d5801d02d2146414584992551065e00b87b9032e11541ca8031245e12c420386e50de24c4c561419789ba13645c984d909ba48bc5228bb9099a290200bc46b09b2137c0e88b1d09b62e241fa83ed07de24cc5be845b00621b8436e8197076e0ed4532889d15ce28bc2668b8f03be1a8c815801716762d4c30c82f104ea06644ae446b89b2137c26d8b8907da0fbc499845b08aa0e5401884992432037c257916302d214cc23583de83a3116c0e88fdd0aba04fc5cb455d89be136426d8b8908b6074463686c10aba12bc7ee8137139a1ffa360d18f07823f120e8c13108aa00dc0188f87176605dc15f87e30bee41848db849913ba0fd41ca83c3238e0e6c3d587df024e422c0e884df09b24b1c1f68819002e2e3c26681050d81206626c84df15ce115401886030dc2065c26e862d171a4be45a982fb128248123f1d1a50f7105de15f85f702ed1ee626f84db09b22e22335cc970cd647fa269c1470402324a22ac13109a611540c78c3b09be1364517817919551156269818f026211540bd86c189be1364517445588aa0fcc62192b70f7a1ecc4cb86af877a30fa22ac455079e2f5a22ac3f3079e276c22a83cb17f5196611d82b117a1134e09884d30b0f0ef41e28bed04062ada269c4d309ff330c1e683cf19ca080c5f844d389a613fa295c9970b0d134e269852b0b0f0f6c5f6452b89a600c40ff81f719264b5c62f44ff89a613fc66982010276324a27fcaa109a70fcc1e683cf08a61ed43df92b719ee080c5fa4453a3b6265c5ff4131826230541ff8c2b07e60ef41e68c1d1832309c55c92ba882f1acc31642af89d61abc3ed41318262050e22884dd09b225043ef87ab20dd035e2f780d7082d04c6611814302622f4a0a1cc2307ae309c5e787a50f62265c1e08c18826304c409e8c088263050c09882af1832114c60a84cf88be02d2229c4df079e2f4c1ff83f3244a30ac60e87b50f7e4aea157c3c10287137426c8c2308aa050c60a803b055e309c290881907390abe611845507b60f0c5e98ab11831050e22a83cf17a62ac41de8c1882630f5c61340b59172300a02cc5870fd100c63dc8059016a302432c8c2b0062134c2308130816b02d401887b90cb2016461584d302630fcc3f18c1c816b1ee402c84d3016a2f4c2298afc816b1ee402c8031079a080c6134059880200c63dc865909a601640188c1519ae02d43ab9024816b3ebc1fb8089a576331a018cab30112016401884d30a560e743d587e70cb2136c26c84ff099e1b0465e40898f7219642698c15016a335a02cc7b90cb2134c02c8c1519ae022405ac7e307ee331a044c05917da134c2298461199e04f461d405989a61174580865909a6022401d84ff18021964269803b09fe2c9401f84d3007613fc00e8659155e275c6888ce900b204c40a381431212329401582af019a02d2044c0890cb2134c01e84ff189e300409e8d10811319642698b0f180200f40448b2587b6345a587c4d30a564af43f387ab072d2c06269845d007a2c0227fc52b09fd2c06269852b0f72196461584ff89fe4af24f5c4df09ba136424887db0fbe1ec43d589ea95fb04f46114ab9a5821ef255ac4df09ba3172558c4df09ba136402692b907592aa626e84d909211ee655887b907962aa23dccab10cb21ee466b83cd079e345c1018c008f732ac426984df09ba2ad455b87b9079a0f3c6728bff009a0eb43da87bf24460fcc67b47b9956e137c26e8cc319a60f6c5f6804d075a1ee43af802d0f7632aa55bc3bd0786334a55acab109a62ad422992c6956b333c1e7820317f52ac655884d295671174269465989a60ffc32c8ab189be136422e8b7c955f115c04446598806137c26e8c150cb20f6c1e18bed198601341d687b50f7e0fd495b8cc68cb32aa466784d319a6196426f84d902421a345c64aa987ae0f64550ccd304062fb254dc13d17d927ae3b383ac8113137426c808893b7136c26c92c317e9275e5e488b99fae476a044c08917910ea60bf83a889a7134c68f840307fe0fd46168cd919fe14bc7ed44d389a622e466c89d719da4c444cb49d789a6080c1e18d1a932f137c26e92b0917322e41e68d1a9173080c269cc0509a60f3c66c44d3917230b466084db09b21b0c0bf84d30fce1eac3e448b99172100466c48b991720fdc67f48b989be136c2bc83e51f5e1e943e4472b80de01b444e896c8e0b14cc33c85748ce3242c54e44438836096c33841498196110c0a4444ba1be4b52007c00f0032112a371c8c3194e13e234ec0390dc518460e0927a859f00743e28215059d181e913815f13ad15fe22c843f1c8d0b3e43d81b8830f041c08cd2d5023240ec0e389db030d04469868110843710041ef4111822209ba0efc6a51ee61b420cecc831bde) (ReplayFast.packedGroup 6 0x3a2436184d5093e295223fcff717dd0a2e2008e1b0806389423f803d05160f6c43883f71c3e09ac1e8824b1c0a08cc552428b8802386c2018e2508fe34d4145845288ff08b41218e191c0a00f44f2446b848e007a0eec23f0a5200b40fb87bb03ba37cc02e8e0f0aa6253a145cd351c3208f464381f700ba37cc299828b003d0ea61d4805110e20f5470d832908d638121d4c05108fe0ea4255805108fe120c0ed849110a2235c8ff44918d9247fa241c05109c6015c86789bc88ff432487c9023104a096c867891488d700f429783f5080609ac70f8d9f049601d42c08231041e3e8473f876909861eb453643a980a2116c70283a90806367a22dc25304d50ea67118523046201cc1e78e1b160a0ea470c44558392457a229c2031c4500163348591000910964dc89c680c7011406c80628847038c36943b99bba3c82196ce6503f23b2a194c329048a0632194c24504e20ca42c585b90a6e4bfc16f4329848a09c42c5805324ca16e2112c6e506590636932827081af09645434085810a015c20990c920d6035c44782cb19b61c7441540d7839602140a681b3082620fc83585070ab613ec0d590c901f61be41328253077213ec28386f90d0e254c4d383810652287493682251935021602b8041027a04ec09481cb003a021406b872b118a01ec0c64085827604a402b808508460b840f5442380ae010409e813b0396007421182591261108e0208021021a04ec042888f03964bfc7fd86e722062304835408580ae010409d81cb003a16243408085111e3fec3728ad703c9104e0e5811b0ef90f9e01b85270eba1d6439b87ad100a0e2c1cf84cd24110f964e7877887bb169c6384185830a0d7a1e9cd2f047a34a21dac02f21b5027e04f80488767135c39891d6875b08b46568cc5075701fc8b9439d8c42187444b8bbe864b3fb420f42f19a1232fa16bcd391b150a2e33c909683cf17dc0f3862705160a5c0ae8bb311c10a2e50185f705160b5c54289e704aa09ba16bc28b1f0e280c09b82d7121609547bd826e8517058450181e70c4e13f40e392270a6a23f482541e781c6079c8bc818e83cf038c2fb862f0bee0af4145419188061b1c36481910e0216dc135825b038e24448c383ff031e03fc08281210a0506460c884831c8906462f885370c5e038e38c862303ce1b1c17880e3003a18840c889270b5a43b2178c1e70c3a188400a85b704d500561258015112d079e0418325031e0c941788621073a04140e38a85003a1c6436889e310ee06343508bb103ce09a21ced13b05e2071c1928249020614e438c89ed0c3a188431186f9025a24dc2d787010d42449a1ccc0a51a450c9617880a521d90bc669180a5259a348c29c81c70cda1c644f6801d0c3a188444b87010d4206340af9126855f04ac094812d003d0a2e08381c7227641cc390915f20ea242414c803f1142015c1734227a262255a000c00108fd07c60008fb283bf00048d741d180021d420cfc001033d0666000872e832f0004400416980021ff20a1c0010ff104c60e38937044d038e3f48a9681af041414640b59a462262044c5f91ee900c6095813706bd005e1929348800b14cc4828518800300041e180168003000400b800507ae338200bc0010062339410180168063005c00283c10406343200bc00509b6136400b803101122fec09f8bd708be41bc3d587e709a205f45f44089878a0014000814719c100c6002803119420f645f04031840200140008d0d0782339200bc01700620f4c0e8403180022fc41de8bec802f00140008ce1077a333a002c031000a116401d84dd09b20e6424840058002005c2c380048103072c8d440318002050c01886af187500c60a180b5006204d409b83bd17da07fc6494031828602d400b801d010200c40c1800d113900c60a1801d002e0114242808110f602d401888eb045a0ef406b83f70112100c2fa9061236e037c6638faf19ae038c401852903323ee206bc017008a00c466580890f821f4c06b83e318fd020600b803100f6020403e87ff15d6137c26d84dd09662e0a05ac00109fd00162008cc28003000405a8005074a00c426f84dd02d2065c6828c4b0bea41845cb8131156a0eb41d58c6b009614fc0f84197a3b604c609880b5002e065c1fb828a82d304c400080b502d2133c68641698262137c26e84d908b2124415789ea826300040b48cd303be476a000c169000202243de87b30261000600b83f7032e02d4000828b8f621e94178828b19e50bc63da87bf09be136c95f84ed07c90a2e67d852708a20e5a000c01707ee137c26d84dd132e0eb41d58007000213ac1cd87a51f5e0f9c1ed8bf483a3134c66940b582d202d40e88bed132e077e3da87bf0113005c20183f70112335a0e8c0b502d2005c20183f719ae331c95d87bd0f66476c1ee8cd2816b4c441ec81d0801308f482f4005802e1004002800903be30ea004c0b5256a1f443d98009000a333c53183d908a502d600281df089202d20efc009000a333c20983a503be035c3e887b3132e2a6a0efc03109b6137426c8c7f1f0e2ecc8c791a5175d002621e84dd09b200243e887dd092105a620080168263476c2958cd28013137c26d84dd084a108c00484f307661edc3ef8aa8816b005c2008c3a800b137c26d84dd016a10fc0b4842508460014098416989be13743e887d30f66))) (q (q (ReplayFast.packedGroup 6 0x4c428691c5075213022a3d0ed001b09c41bf81c70a8e4bc41898545020e003431580310da6057c8638cef1242449a006c271020e0dfc0e38547062604ec09f854501fe04140d687c51efe1b4c11a90c7001a1bac49083de8a8f03fc08285470a9f1f14135454784e2041c18385450c5600c40b185471836153a2a3c62b02c6041c01885450a8e153e3b0827c8a8f04ec1578105003a0a340328271060e18ac0af837f062603fc0988cbb0a1a164c092c125157515164658271055e041c00e92ff24ca09ac49a88ad05be01b400f4541877a101a13dc01d04f641f44af41c5838a070c4db42a1854227e229fcba316fa272c5ad453996b60bcc5904345868e0d1408944f3847a423a0cec19d1715136619d84d882f7023c0bd41ef8d9207ba1eac43f07a90f9e11c83e6824b04944b742db83560b6a259c1ad09e5008e008802286ef191c1bb41e78e2a12ca0c8c19103cd0ed601e83b4823f008408f45358a7631ea276c1ad09d90c860d6832089d706b4275452b8ba609c228ccf8512c106d62fd81b48a0716ac2d84433847210ca1a1c237068500062e88000851f0a3c3b144ff86e2257227ec01d0c9113ee577888489ef007453242e182360b82279c1a10c5113be14d8e9889db06842da432183420c82275c1a10c2d0ee61dc82011a31137e26f8e3b088a391a26fc45f24e90a6614c82c886330c64819419d8c9a067225bc3db003d0f4e3868a4e87070f4c11f823b1b0d089e00e84de82b714ec25b40b384e2089c38d81910706056c83987210166098a113c2710e3644ec863818f0e42089c13144e78006116404a402785560aa401344df814a026c4b681c7030623444e944dd8412227a26dc02904260922220c5e30882119c213449389f6141c32086f88873124c21c433d98de2132117cdd91b6e08bc6e442758d2a09d419e831c89b3055c8b444d78d3e30d226ad257045e08ec6de417b81da05ec37e44d3926e0922268c3cd0d19133e06582ab1a3913167e0823d1bd90fae0a7801d114a00fc4b641698f9605a2123c369212d04861ff812124c907be48288d680b30bac72781ff1c26154c1e68d7b00b2408c1f58247003e209433787052029016672781ff05d6384c1e681ef098a016472c44c5879a36241568e5883df361c1168ccd047e094c694865519221b542d492e480b30a7402c8d5e839b2bac6c040598aa614cc00e85f70a3201640e686310c5e163c2e48a5680b3154c299801d0bee14640f784c500b2408a262c1ef057e032c14d85531b0e14a401c8533003a17dc28c90ef0e0a2a243f48d831a021aac0ec8d0f0eba46ec6c041ef857e032c01c829b0aa614cc00e85f70a321bdc2c281ef0b1e2a342c68d870e0a27246aa8d010096299c6bf8529086e01e40ec8c291b010fae1ca81ff1c26154c1f59023098a39641168866898b007414d82ad053a36246af87050bee24fc90643eb83fe0e546948e130aa6101c6c3823f07d60ab414e8d891abe14cc2fb8867210628521f5c3951cb10f5659590bb20dd0e4e132822b14290c66036806f12a102ce48890b7126e02cc12b8c73037108c64c78270839f259c23b8a2280871b9c37786f723061cd2001c2611ae60f3c0e78f1b1e02000c021803d04d6092c1298ea7072608c41fb8aa51e1d08c60e78003008609ac1298ea704963c6c780852f007a373c65c8bee839f010c1308d731e02000c01e83f508b6100c138826b1e1e3a9c6e7824b0462160473f81710109010e1308d7307b63f9a001c2611ae6073c1ea8f1900863bd41218ea7048e3c6c11686c3083e200c4038fad101a0fac00180391f6a253404a824b062e0c6476480dd17663c748c881f91e2639dc30090e120b90fae02182431d4e091c78d841f10161d7c1308d730a523bd411681d905360ac414f80951d92029434041cf8086090c75382471e3615ec77a822d1e0200f43b2404387d6285477a82611ae613dc0218fe7039e015c129826f21ee46cc28281cb02362f647fd85d50f19010e11682611ae6010c0208d9708d70ac404a43eb84c20f6c6b9426184c20fac78d8aab045a090c753857b08d63c0477a802f0ec911ae26883cd1e310fae130806708d50986555805109a23c641e68f1b00ce3c046a581f7003a24e46e7802d0e661ea440287af0e721e943d88fad09a23c642a98529099e13dc64e857507863c2402683eb04c20ebc27885470a8a158c2d1870703e21ae477a42618536154c2e38bef1d4e0984474876287d73ebc016857900ea2ff48eb84c507d513462b080670d21133e03388fa839b154c0e688e90dd506160c2824889870fcc1ef44b38e221c2c5e344918522153c14a40178536005c4cc448386fe1c7a229c2b1056601721d9c039047a0ac48f443a98536236a145c88d0aaa0f7a13ec27d0b8a29f213dca4b09650776138821704dd00ce019817b076502560ee8e2500a2025469a801f07ae114a0eec0951a6a0a2c13d820303ba219c711427b879a114a0eecd9f047e166401a8e1b0e66443c00e820303ee1ebc4cc8e231be61d7c29990971c32092454481dc812b0a2c6cf803507520f3c1ec83c507b621c47128e1b238e388470e8e230f92076c11f838508a215043d287af0f561ea48878fad0e721f9c40284831c0a3fe427390350c36160c5f780950b9e1a5c0ab827b0edd120e1458e251c32) (ReplayFast.packedGroup 6 0x572049c9c1016628e40dd809316ba03e457a834705f20dcc3cf87410205024e19c8bab138202cc51c81bb16ba03e457a834705f20dcc3cf87cb0f2e0d845d184bf173a1a8c834819d012605cc05f8a7f033216dc087815916fd043e0598a3913822e8c25f8b9d033a023c07c8af516ba0be4834848503760d1c1b9879f0f961fc45d48335021e2e520cec9c1016628e40dd8b5d01f22bd41a382f906e61e7c3a0823081f303e40aec339175503e61b1888f16ba2ea40598a3905fe291c3cf87cb138200745d182fb01f22e74242848b0d462e5408e915b05ea2dfc1f780b1033a05741db8af686c72e8c0598a392646085e311801d093a085c964400f8166003c51c4339816628e42658ba2866b2e8c245833885f72e8c05984bf147103e65d4837120d20bac36582fb01f22bd2118d13f16fd07460068606816702cc5d1800d038e07445ce81630315074625e8baa821f0bd41f78406801f072c1c08b43066a223c57a871b1382003c047809314fe16dc93289bb04ca1b4c17583070d46231c3018685164615dc5ce400f83960e045a189c116fe02c42c68ba902ae0d8c19a8ba3037600740e89345021e12fc39e873f173a1d2c3f786a3030231c48ad80ed090a122c0a5800f04622e521c0d2f911960e0219ac33506762d744478af482bb05744e0806f0a8228e426588e5175629fc2db80a3080d0fbe4e08b7f016241f408e83e1081a44ac1d2811110c6120437383ef00de150420843efa43210bc257811d09021bbc373886307de41f400e8af70f8a01b448e841187be28e41fa90ef099615645d542f5a0fa047400e83a307420bd43538a3922b62bdc2658377076e2eac1f6819c8673213c5d1415d8e2e2e8a059c01d038e0034284826b024a02841128e4502ba2314146915f16862bd419c872104e202cc542871b04b6078c60d8017119614542a68b22846301bc57b419da0fa435c0d584810dce1bdc281913a82b31c644e080b102b210442dd8bbf0e022c8c3218115172905661d2846f10c62e52081c9c1202e2dfa07cc88f13822d740e082710a2609bc1c78ba924021e7c3cb874d0f0e040c0ce8b43111e2d744e081c1003a014407c8231147103e6125822d05361acc4a585a7066a3bdc77c85670ad603e47508253151503e62bd85a1100620247d687f70e8e3e9c5f7815901f1040e447838f16ba144c0ce8b43045a0a6c08192e51472014419a84fd1ece332463c45a782aa055c6328b428b27003483145138b2628e417582ff05e62ea4591930121462d0c1398513071e2eaa2c9c05f16ba0bac17f85811751164600688de8b1f1b5c36d85da8847092413543eb801a2052095c00d025509e64a8832e80d301a413c4391a4ca41da0d6c01d035a2a141388231830a0f641f541ad88460e4411840d9835a068406c80e50591163618992648b17003464a4587893a0c441c7801e81ef1d2407b45858a66425a07bc45f01ed0fae00681c7211a0faa27ac00d09e9160e006845483931c6c0e488d28b030034497456385fe2e922aec00d13a9134e028806d026a04a4532890909a5153e2e0871322dd151e15d810c8a8b25ec8b94541801a4b52244c489149a121c521451980de01b400e887b032a0532286c2e12365126e2948f6c891f31341494439853623ca1bbc3a306ee3ec221bc499086d10c610081ff1a590ea64df8a2d1311043606e800d02190dee34689a6851b0a340898a9314fe08940b184bb151d0a3653f84c91525098e03383dc848b0cf421c422b85fe15b445f837b0dbe4b42112c00d11c108660718886842f23dc8484185801a19720c1c909142904ae09b812b11d5057e1518d5e82670494098c0a504e10496006818e8233170c3b888132052137483c41058042123a007c01d001d03fe054819b1fe2098a04fcdff1a7d017e00681c7211a017c4ec40659bee0ac491a405f801a45b402f8147001a0f2c04f83c102660c340e3908d003a242c0dc828d02ba01940528a150726094c0c140fb9216126a02fc00d038e423400e865d07b20faa02ac119001b00340288055014a003202acf81001a03ec1328107001a03fc0d58185003a041407f88c502c6057c02a810701f6017c2ff9167001a4bfc1218cfd1e6244842869147205604c409f813b06fe049428c40ff80aa041c07d805f0bfe459c97f88bd0c5624744968a850c5a3ddc4358d4a80bf003407d805501fe041408381c7014a092413281831fbe017c11541838a0a07b418385cd193103ee07d85dd001a01440e38107020a03fc02a80fb0306085c052801d030a06ac094812d0236229c7c687e50985085e0d687c51076142c48f4183801a0144095800d01f603fc0828107135617740c240fb801a03ec0528a1481f7003407f8105038e007407d87c5059e085c0d5818302c62314122806d00ca4cc42a041dd877a10c207dc00d0486071c0ee8b9080bf0b3c49b811b123d015602a80fb04dd01560b08055001a453408383070cfe08644ef405581f600340b0808301fe041408381c7003a09bc7fd86e71efa089444e805500be22ac14a86ff1a9903ee006816101fe041408381c70f8a406441888fd0d5203ea006c0ff020a0abc006854f1251003615781c701fe0414006854f037109f60f1883c82633ddc260400d82c6151c13e81630306151c0068545055e041c07f81050ec2)) (q (ReplayFast.packedGroup 6 0xc7e1e88a8a8017090c1d5817108be0f1400540d1853638542758224801700fc83787af0e921e947d7803d0a4e074c0a3800b1e8a4abc06780d1093e3b5479f9245057a0d5a18ecf491e720e547a582b50d7a41bc3d287ab0f5200f43e7880d100a0c6c0d48bfd1d623b54116807f1976029c06584731e7e03a41e88271059e2a2a053c00d2101002e00580711ffe029a18dc325073d09e600e803f20fe09e217dd0ff26290bd61ec82ed801a0daa167c37f061a0c1c1a8427b803a21ea136c00d120645ca12ec04107c5088616d8087037106f60de838c843b096c236419f934a2fcc14641519196067a0a5c4cf055211aa030c8cb065100960a58047004a071c03083e3214604d409c8137079a124c7f1878e829700940e380610a7604d40d0858707e609ec0f24061804a04e409b84d0804b01844658311004a04fc1e6814b1f9e4a5400683bd07d604fc09d8047003a130c7f18deb03c9052e0308025001a0ef41e68311027e04ec023853b0cee240455e814b0c620974482414b82a2348a012c025093a018418983cf2076052c08b8401142a09bc1d182ce82a319dc465801d0c7e005410d8a17138500960128061893a0bb41f983cd05ea011c2c0849d003a1a3448092ff05f618941e7801d02a222a4030821b011a0874110826c85f712743468581008e0bd4480861f0c46410483e8c6303c90bd624e83cf19610bb61e7814e859b14b424d40118042004449e821504e10ae60a38088853307d46a84275893a24ea130c037084108c601480ca842f1bb42234177808e05da0efc8cb072106b624f91b6833f014400f419d808e04320c9c07f0325066e29481d88333118451e41938486439413488b106fe1c020c4c2d506fa0dfc362418185aa46ca0b9c0450a8d05be79082031af1057627185370cd50566218819282af348c3164115876a0762087c2570cbd03be22980cb056e226a002c10f000a03bc44786ea821f0014087801d0a66045408081090b0a055c2ba827104de154426987c5042a2f120abc533191a0db208ac6eb000b043c006801d01fe0f5c29985710ce619a41e183db10c640cc5758115000a1fec25c81e48233000c7798ec11dda0f547774115a61a03fc1eb85710cd2348c1ed9033021e003400e853304ca040c08a83f712be079208ac26f04ae2852087c0ff07ae24ea081c61d002a1fea07fc67b07ae1bfc8a182c1020603fc1ed90fa82070f6c81d40ff8cf61bfc8a1830d04e214cc84b8c8d0a5608b41eb85750582275414d907d12f20f3407f80f9221e368c54840ffa21e363207cc48907f903be2998cdb0ae9032654180ca817f170438685da8167219c05980511aed02ce1eb8003079a35ac22880b31a4e00dc2998599073e101c3d28fad0f620f0c6b6801d017e425c6a281b70a3635c42328aeb029d02fe433822d0ae219cc002898b200a354c1258bca816735ac20183f71aee35bc2938867048635a46a983b30d86281c1d380950d123572019c0d1006502ae29886d280b70c0482c40198032016c0b7892c81270c0414c40918e520762035c06b035a024497f8b5b137e024c5a08ba710be1e5c3c3879f0e821e6c3c1869514ea01ac007871503820d8418881c7001a02ac1668b211726045431e81df0b76170c08880b3033e03fc0ed853905a502ce42f879f0e8207040cd912f0192023c033910681234bfc5ad89bf01262d045d3885f0f2e1e1c3cf874114ea01ac0e08af3038e003404880ab164209d40aa81888157428c08d830b04e6164c8d08067234d02461cc806b81262d0497f8b5b001e28dc87487970f0e02ac579806b01662e9a035c00f25fe2d6c0498b41146e42cc87487970f0e02ac579806b0de629f405f8b21135a28dc4df800f25fe024c5a090b3015601ac3798a7d0b6e1c6400e8b5b21d21e7c3cb87870f3a204c57980bf164202443e58157128a0c747e986930db61a5c34c8b9b0ab20e745be8aad21fa163c28e87c2817f055c13a8ba70b6e02fa035caf316b643a43cb8787137e07040598ba700d62c8426c80bf0db616648fb406ba1d21e5c3c38af30f3e1d340ab81c1030203bc3a089451a46428c1168273063a0c6c34c806a817f1c6434d84d88167055c5ea8275015b09cc05940aba5fe2d6c0078093168226fc51b90e90f32206c3cb87870f3e1d043a68157216607044a28217174e1a5418f8bd504e602ac0c080ed019e0b24301886d106e166c03540ab946e024c5a092ff16b6003c4df90e90f2e1e1c10b8ba717aa09cc34a90b3038202ac41b860310a902ae3798a7d011e28dc0498b4125fe2d6c00790e90f2e1e1c10b8ba709ba0c7a035c715235a301c06280ab015a083c03591508167428c5904093810628dc24e800f25fe2d6c38a89bf003a024c08880b306220c6407c917714fa02fc47240f98d5a4102059d2ff137e007405980bf81622df2059cb5b0382003c0418a3715e60d1c873879f0f961d043cd87830efe03240598b2105da14fc5be84f9074a218c0fe82d3172502ce0338af3068e12744a286530b92428c1858ba704e6053c07682f904c20ae40eb8203092a182485a8daf0fb5024e0418a3716b626fc0e085c301262bcc1a390e710ae1e7c3cb874120221e8c0fe882e81272d6c38a8083146e26fc05788e514fa0c441c78ba7184a248c603879d011e0462007c093001e) (ReplayFast.packedGroup 6 0x1e06888cb1b0e01dc00e917500960f44003829b03aa355405380cb056e0a8c6c48d5f0cee19b42fb82d506d2006c31840a79196361c2bd83f71afe10046bd847b1086127c25086bd1b0246dc6c4407781a203041eb8d83079a35ec07f8d8908ae01dc62884a301960a6c152800d008a02da03bc3cd1af60f5c6c180ff1b12115c83787a50f62232c6c380c10a5e0e141e18d7d045a34040e9807f000e029c6a380cb0a3606dc03b84651b02357c07480ce8183034406a8d29079a35ec46580ff1b0e0e0c6c48c0b18a2443c3d280cb054a1bfc7d680c11abd03561eb8d83079a35ec97f8271142a001413782531b121d4c22b80051b1200f497f8653119609bc1c182710ad209242518d5f04a60c8c07740cf9b0606dc6c0860120b9030615d80c1062e411c1918d5480ef1ddc06780d50bca07842a140018a3a023c2bd85990412159400080ed1af6108c1258c0d070e0ef46be40018b9e2f9407a85ed0ba217a40cb87750bde36042b08239000207e414d82a300ee032c1f58d7a81eb177c2b0808f0b3208246af8e1322ea0004211824905aa0a6c12c833f04e103b61c290931815021e2bd8d7b006e255203bc51d0b9e302c130882f12f9012e70991750002232c6c380070016148c0258d2920061d6440290011afe0fcc72c404b9196361c00384011cb1001e465838301da3402000ce131196361c00581f90a4645d410085cf0ba215942b68087199a35540ab804b0496096c00389a702b6000403b838901ea35fc1c283f31af500064658d870ba2173c2918be502861a4c4938d89252a178400088dd01e9056e39d8797018a0dd44c88265133901de2f485e71abe0a9c6c040079c26002c10091750a4607e44658d870b9e17442b2856d0096092c04381571a5235546668007060a3e346be838700ee03d62bd87f70eaa1d5c3b58fa7033501de07a80771abd03d66aa82bb057a032c6c48c510e4a35ec1fd8d7e80ef17946c4867d0435001e12588cb1b0e021c0ab8d291aaa2f94186800705aa357c03b80f50bda17a40a140f587120fdc6bf40778e761e5c0628375136d001e4658d870af62f947c68d7d070e03d43ab8fad0f621fdc107820d0fe6001c03b869707620ebc31d8169081d012e4658d87010e055c6948d550af63334622826f1afa06241bf8d5f0e120c3c18081eb1c7a012c349815b0eae03d659680f482b70e1c3d887f707620ebc2f4878506ce2a8a043c253022e0b7413789a706fa1c74184891f0aae021a0abc08f0b323554211824b103d045e12982dd04de0c041be837f04be155c11040f7879e03dc6c4813f02b6057c06540f785360f3c15b82a5019606746af40f5880235ea068c0591ad102de7cc8d5e816b3f8c2858ffc80d345ec0c886d2809b0074597403b91963532019c237054100b63b0824902f5002e01980cb016a3bdc01d9175009a3ac412992c505ba002c0348f4a801700b4795800b016a3bdc4658f490076023c2799175009a3ac48878253054a3b5403ac18904dd01a6799802d1e5602d477b813f16c63d0c76a83d51e7e458c575404d807600cc065800b011e02d477b88cb1e9213cc0168f2b22ea361401b8527070a01cc0ba83e71e96400c09f8b631e863b542288c0b1f3a40d403487a4807702d477b80330276032a019c0b51dee232c7a4800b005a3cac01b8527011e284422f88f90f5e1d2427980f4805b002c04780b51dee232c7a4802d0196063c5a680331e961b4c35e81988067002c0168b4d0196023c05a8ef711963d24019829b057a13cc76a8529019e1a72019c0b51dee232c00583f31e7200b406580331e7e14ec00e853512e619f433b89e30da2141460b84ad0042045c1bb4033811e11242628032805b002c1f98f3900ea0f3c6c2802d016a3bdc8ba803b1e960ef41e582c116c63ccc7a183eb1daa013479f843d0e4d00ee005808f016a3bdc4658f4909e60fcc79c85790a4a1af48688fb90536200c1f58faf246e3cfa005cddb07ee002c2008f2a801702d477b88cb1e923ce401d831d014e032c00580d1016a3bdc4658f4900760c7479c800b032500ee758803b01960e5405a8ef711963ce418e812b030645d45b182e900f306b423d403b9d6202d477b88cb1e923ce465b803b08be0e7c3d287a91f5e20148f191d90952129c6898fad00f2149c2bc91f917fa25343f985c10d7602dc7cd81f1102e203c3e590110f0e43c412891a10bd2152a05ac29d01ee055c79580b5019613cc1558bcc853b02d406582ab01ee055c79582eb056a2f3207bc1571e5602d4065829d1e8611647a484031bb6284419280f70f5e48aa192c0b502ae009c795429d85d60f647094157879e38da05ace3702ae0bac05a822d079e0034795910f05360a743408ed4816b0f3c795826d098a02d20abc13d1e860f3c795805108a2055a18fc25504262a7205ac0b5221d0ad618f8d12855b0b1450e837a82af0ad409d80b583a60a6c77b82ad016a3d2c9328156856b128c13684d5098a232c1924183872a08b40c18f4b056a04ec80d8ef6830708b40208335027604a409a8ef71516128c02b829d1daa3e1c5d985891146060a19ac451027a3d0a192c45b1515064e709917511963d242628d1301db094c16e819281a303b412184011e56117c2518e1522ea094c0c486748017117c076824307560c7c00580d10945)))) (q (q (q (ReplayFast.packedGroup 6 0xbac332918d15c6180c0a8405580aa0f642c84055893a269c2428add133a023c04d80a104c60152012c0150046042c848849d0851005600292ff093a008c01280610c3a188431180e30e321b44352801502be086c13880878fb209ba012c62301c6021c1898023026e19b4691830b0122431c01287190da24b34008862101ee157c0b48916810f008c38c86d100c2188c07180230c421a9404390411a46142c09c8d4d01233f8c0f587d904b22b2a030c49d0c46038486383cf0e3200140c1830b0c46249c35289130276188c0708061012212b419588d91912239c3a2823d221e421a0c1c62301c21874310913b0df102b6740845924690186030871900461b42030c62300c22bcc311806101c627ec35181ac80c31a9497f862301c601840cd8b2680c34bfc07180a700c21e1c3cb86a3001e01ac8738a2080c31a8c35292ff0c46038c05686a30d4a1a4c31180e30306061c0304183964e2cc45ac81831fa626b458b40ad97362d0430c916b015a3f4a0c3c37101c6029c35186a50d26188c175830b001e01ac84287970f0e061c4fd81ad897e2bc20c3c18703370cc41a38a12830f061c0c18b1f097e28220c3ca13097e2cfa0c1c4d922d628d2030c6ef0e320184242884f0fea1e8431180e30e2e41a417c8182830b1c644f6418393f606f4567415d8142089a085c023021502de00680b6820b060c8e240b381fe02ca009c0130209056e00680ea82a3008c3694131804640aa034c02300d1049e12190e48213008c309410789b60d2a080cc8b12fd023611b821080ab00340ad4053801a0b24188830304e209bc0989227142a095c2599269090500ee01d83db04e20f5c0c3403b87b6003401d83d7089500ee24e827107b60152013c00d0895008e01181df004e014424b815d05bd008e0ef8051004e008c09381b3119600ec30685b90336007a01dc05100a5008e0db8051020e008c0d688ea8047077c0138023076e040401d81b709ee232c1fa83c50119040602880530c19008e0ef80511f7a009c083803b08fa054402881b702020424138801d039641c4475826b0f8a24dc0114107804e00ec083849913a9009e0ef8051004e057424e82de82cf0424024402783be009c0f288cb05d9029e23b8184804f232c028827124ca01441fa80271f7a014c0df40279f7a232c434802705be28646314027a4da3ef4053816723da009a0dfd26718c506164b38185039d065e97f8a6a82af2c14830844682430ca4117403b80a2348c01d812105be0382090c05109c614dc070815d02ae1b2410e81ee807703841ec80e107ae00ea070c05101c2232c25b40e191960ca4201805104e20484465868d01c23ddc44181df055a269c0e88c9b0476065a090c05103be24d2070c12101c20a5456f829100a23ef43c5827081c3038406e81b780a2232c0a681ad839609c2090c1bf00a2232c7ea811b0396053403780dd04d61f140dc817502423ef414b419b910209aa0cbcb0b085a196a0b4c40302d202440cc416987860f0431f8169078a0fdc201808f21521a0c0cb82eb03321bbc3529159002a00c405491750c322b544668713144218444c283a9090e26820ccc7190da1065e38c89e882073cdc1404015878a0f040cb814f21f60f0c1de81990c7e0c4c96688af0e3219b43108103002a15542958011122d06661e283c1032e053c18983c309c1065e7c69339215106560a7802507bd064e148859f052506461e78406830b07044c6415fa18e057a0c1c0e3228d01e601c8078803b00746f24103803a040a0bdc01d09a505d600e8318820b00740824169803a086204cc01d0131057e00e89c282b7007485c4157803a27820a1c01d08d103de00e89e281eb00744b540b9803a02e2076c01d1b7d035600e893081a3007463440cf803a257a060c01d0d5902de00e896c815700740ca40a7803a0c9a048c01d1175021e00e88888057007401540798466024420f40778002080c005407584063c82030c0050d1d016600280aa8097353400291e1053235e2016c9750989009e27183f50961001e06f84f4800300046bd800707fe361a003c0071a5201dc2cc8e1322ea012c01380cb005a0a8c12980751abd009e0008d7b07e635fc0038d2900ee384c02580f71b060a6c8ba8599070615e41f58d81087a48dc3e08faf0fa6200c5da87231abe2d8c6c4401b803a0612000c00700020e0c03088b280030e540038d2900ee384c8ba804b11960a6c6c38001010e3554203825300ee0e540038d291196361c0438d55006e002c290839b0f52201443a89550b4a362427886b3078e194c82b81ed05aa3f32000c0771c26232c6c3804b22ea001c694800b0002355496282531afa09bc16e837d03120b6c6af82a505463624065813f1b0612041ea81cc800f100c6c3800700ee006c11682431aaa10046bd803d014e362401380cb00b2117c5e68d6906360a6c15191750d660d746af40278806361c00d82431aaa10046bd80a71b120fdc6bf8027088a01e46c040278806361c00d82431aaa10046bd80a71b1200f411680070946009c18d40a7807a1af422e831a804f0a6c20b401b814e030461984011af6006c0658027056e0a8c6b48d89016e357a060c01b05360034065872120e60adc1518d891abe17dc0e38670816f01dc28a9174814f01dc005812b040235a200dc0770095) (ReplayFast.packedGroup 6 0x41bc3d7875f000e025400487ab0fbe0f6400184a31dde4124779814b011a019c01584a305360f644ee40ab845a019c22d8047045d01060fc8da8800f010404680670056008c0368129026a02dc05580df0946001c79182a5021a3b32003c3d9004602ac033802b011a01b4094813501be001c78a906f0f4a1f3c0068041000609744808ecd165646fc785846507923e8c27d40b7801a0eb2055c02300ce00ac046806d025204d406f800d008202ac27a81f31202036c05b813307b2008c0c883db02be005482091c501ea0fc20afd14711de18b2099c067008d02de1ec802300ce00ac046806d025204d406f84f5019a010408680ab001e04cc05b822d1eee443a099c08d00ce00ac83787a50f9e0f64001813302be3c5c07383d5237e3c3423283c91f460ee20afc08d00ce00ac83787a50f9e0f6400182a51d8e178c22084271d8a11941e48fa3065904ce83787ab101a1ebc3af84a3200616746e081a91ba9037e14d84f70946242449b8c76815704d409480670056037c05584f5121224dc14d8c770945023603383d9011a04cc14d80670056008c00683ad221d04ce03383d9011a01040158003087e04340038ec709ea04cc6e680b7045a443c14f8ef282673b1c4b88ef281f73f6460540298ca6009401492ff01f502de01080b718650486929800e823f0d140898a7106760d54534921f1531046624e814e81ab025c06a88cc82030b540c940fb9436269a079c29f01cd03566fd81f91ed502ce05990a4816b233c4bc40b38d7e025e5078b1a811b139c015408b92ee024a03fc133144501ee1fb86d880c70964031404fa6920a6c0278fef00e6343a027d34908a601ec7e2804e80f7266414d8c9f1a06114c027407384e22d44137404fa692266414d804f004a01cc83987210616071c07d407383ca0c2c199404f8046013c0a480730da615740d8407382922e4c02780cb056e3d042338f35078a0f0c03b407182f21d1c39b889101e5011e01b804707b20572023c3f7006e0f1402383d900da01c48b9807b048601ca03dc02b072a00dc7c480ab09cd01ce01b807122e608b401583950046471c1cb87a9100a01cc788921504523bc2039c02b072a008c8e38071006e45cc116801d019a00fc13d806d00560e54039870301aa053428c810d015208d41b7811904ca42cc4ac85d9164d01ce01583970f4a3eb401b81cb026a09bc04a824b0f2a1fcc0be8ea080e3000c011802b006e01c404e807f00fa01ec45e809509ce0bec3d28faf01163aac78891e300e64762045c02b006e22f404a802305f61e947d6921501163a9413582330165022e0158023006e22f404a82fb0f4a3ebc2738003255e0fa4039c49f04e2348c0e587ff001e21fc07c81bb268e1072023c3db006d00ae01b83db007a00dc01580471dfa01cc6e5810125ce1394136845b07b23a8c0458269082646ca045c0950072092c3f98fad0eae07641588eec80e700ac01e80231e0a04049738035011a116c751807304d5011e015803d008e3a8c13580231e0a0fdc6e5803502024b9c039c24b103e15ec039824b041e3eb440187690e6e025c90483551dd9011e01e802b0b2a1392015c03d006e008c782810125ce00ac0458dcb016a011c04a40b5806e010401e92e70202008c782802b02e2022c124808d00ae094c8d9850d02f6228c05a408d807a1392045c2431d463bb41fb8efd07661b0c04a8847140e0e9c4768eff1d860c5c24f80df239e18040458c57087500ae01e80370056372c77682431d46008c782808d1d861394045ceed007e015c1fb809d1dfa16241d98094805700f401b80231e0a0404973803502423bb4361802b082a3bf2015c08b25ce139402b825321ee46cc8f3855b062e047c325802b00820252090c03500463c1408092e71d4615ec8e484331cfe1cdc35986bd04961d74783900309ca0a6c97a90f682030404201812082033c1411e8eec8167092c107404782f23bb201ec3cf006f00dc6b5803d07fe35da01ec599006e35ac86280b31a4e00d401e8001008e02540bb83f31aba35bc14f91e8808f000401b8d6b07660fcc6b7403d807a10946bc80b31a4e00d42cc90c5006e35ac1f990cd23be35ba01ec0371ad6011c6bc83cd007a00046ba80b31a4e16648628bd10eb2201401b8d6b0a521afc1f98fb91add02ce01b84011ad500f614d810d020100de01b80231aed00de1ca803d0b3232cc01b804b08ba02ca01ec03d000208f4361815f0636128c6a982b307a2012a0afc169000208f40228395088a057c6b880df014a3eac887417f87ae35320b4c39502d208f400041699ad6025422f81690945057e0af8d6a82d30ac400040b38166128a0afc01f02b6117c04a40b38566000201bcd27006e02ca085cbef103e1da47d687ad100641bc30a841e81ef09246914037847e076c6b580370a4e0e6c88787a50f5e0a6c7d687390f2603dc6a9825304de00041b882b312e20ac46bc8d5d012a037423a831702fe1b0c1ad40f7847e2fbc4b1838b015e27d40dd910c816716646938cb31ad600dc293800101ee16942d182410d6613c46bc80b31aea0f1c887865319f103de6b592771011038e1a980008143080c746409b802a1a3202acad900aa27dc2648adc80c3264c63086df0d9d01562ae8add0832121424e8499134e2b6c56c870f0c6e13a43f6882300aa)) (q (ReplayFast.packedGroup 6 0x2daa004c0b11362132425d8987001226ca058c069089a041408c8a1f0162132c5b040b180d215b40118123090a122c5ab811d169e02c480583a522761202091c1c30f8e2d3a08cc1c30ada12348cd87c713264a4c3f785bd0b7e182c30786051026175c487872c820b15b4082848d2336264c94987ef0b7a16fc301860b0c1e181440981510bae24943964105801a1424535404d85d611344a1804d14c1016602c909680d301a45128b6f00120412034c06916dd043693780828213207c75c410596d212ec00740df845a09c40e98055061a0f641eb80de81eb414c50f40eb861a015206fc0571a9903261628f7700a901ee15580ca80af015c03d80230ec1031e12c904a80f708b422d4057845a015c138830d03a6015202bc22d089a01ec32b8057004633140ff8ccc81070b0c0a5805480af08b4226807b00fa020c02b92ff04d649940e583d904b205342098907261e0b0c82b408b8b2e14f47cf4083845a09c4135807d00f6096c12c80ab06fe0df400b808b00a901f6095800d01d609b400f407b80fa056c030c45500c201ec0f2407d8106058403e9173034206ac475903a8107020c1768083003e0eac0e58517065d020e2c1854518660c340e58307025601540419349096a049c1674083861a348c04140ab93320b2c02a40838c5a0186352934280ab031c4cf805504de031c055808325fe269c0309265060e1db4562406180c2031c57c408380aa031c088406180c2017c04184cb01bd0156064805481bf031c4fd405580aa018406380df13f6009407a40df818e020c01184cb097e2be40c28af080ab015404181c3134e037c05580830e26008c3698603045503d604684c081bf269c05580550106070c389856d1cf6216c115864f0d7a2bb206dd041000a21f2064c26500c3031c0308a58818f031c04184c7097603d406480df01b62812064c0f50192020c25d84c7018e02ac0118055020a260c50289fd04ee1a8c0cc8e7a820b003428440f5810612ec263806114be296c084827081bf04c435181c913f9036e2a484c08193020c24689a7090a131c0638025140a02940e88a04818f132404140bf8c720bdc2b68c488157020c030828d0156015402f8069140102be05781c3049a396c3b9874108e102ae05589a701061fac4d3884f091a003a055c083017e00945884061845a018413840698992003a030c06115d201a424c808300c2008c2ae8a01099612fc5888613160501a6030822d01064bfc4d289a70a3e31c43f7873f227e023c092819e80c301a40418061090a03241168025134e070c2b680da80c301a40648025134e020c01180ab018e0f7403381c3045a15b400f82eb00c1031e0478860815702ac03480c9004a269c041848d0d62020c0648025134e12340348ae50ada214a055c0c902a2180c0418069004a269c2ae848512d101a6064822d0046031c4c1815100d200340c78401133e041412780aa818f032401289a70106031c01289a70e2631643f687f510461e845f5805524ca0c1c175899b0ada30c206dc06105d60632064c0c9038e00340c581630981032604180c9140a131c2d940c98106132c2648af8818f12344cf40bf898e003a041c08304e202fc54f92ff019102fe0638b0d0106297405f82eb1612268c2e180af1066082c816880f15a627fc80883bf02c240a437291448193269c0418a5d1612031c586859d017e0bac09185d7101e072c08d87871ff61b9c41e910304b2094c13981b902aa03245698929247e23c2064c3412341031e05f82eb24c9020e4d180c700aa07045848715017e39ec04183790f3e1d040648205202e2b9a064c0c700aa268c0e08b090e2a02fc73d808306f21e7440980c8810700947ac80830add03262ed85c115cd031e97f8b091346031c05f89a704ca2a7c2e180af07a6205c4078741202207ea063c9a30376017c4ff40bf961202fc01180c7045a09c41bf8313060e269c563870d0ada0d9431c8ae70b823e4c0f888110d26208c33186030d9a1adc58640c794ba031c06f80be818f2c244d1805511861e7c3e580c713462c2402a871501ea268c584805511861e6c3c181c101b602fc584856d03fa269c185886301922b1a07ac8d515cd037e58489a304ca0c4c1838a9f0a222b1a05fc0df000602fc0a78485012a2c24425811909322b1c4d38afb15e61c342b68e75105220843eb878110920b4c22781db0095037e00180bf029e121458489a300aa230c4398119134d03261698afa817f268c58480bf00aa230c3ce88130192269c7c98ae6817f2c2406489a70e1a000c0e5900d15f618dc2b680df090a199c4138813017e2b9a06fc0030192269c58489a31faa007c563876d04ca2a7a064c9a3001a27fc0dd8b090192158497f805501b7216457340c981924bfc02a40c980062c244d188c30f3e1f2c24e8195018f0e9427c8ae6816f000c01b40ab8192117c2154047808e2de45b884c716bd023605288fe808f2dc40e289b716ea011c513903116aa0f84058854f21ba12143e68743018e405c04780670b15011e5b884c916bd00260b18224800f15fc72640038266000c046800700460f6c6e98067005641bc3d7875f012a3c7c32c8ef88007000c033802b011a41bc3d7875f000e0254004804187b6002a001c08d001e019c2b683c5008e000c11f80ab0081000e033802b011a) (ReplayFast.packedGroup 6 0x504036803907b200fc12180090536029400280b71196023c01483150c5a4c8449580a709fe431c3cf852b0e8202a4061898510fe3a02014c29b014a00148a480150052472c03981e480530a6c0528e1506de07e401482310546399a04dc04700ce02dc09d8039000a01fc13283072366026c2008064813701fc132804700ce02dc4bd801d02820cf40eb81d507361ea4402839500fe09940238067016e0c1c8d9800307b24bfc1bf829b014a25ec09d814100da00e40028243119602f42878e151e6e07e470083c51232236443c887f01f20484359841f015d00e603f804700ce02dc4bd83d90276007401c804f2692099407280b4807301fc052804700ce02dc4bd801d019a04ec0a08243045a232c1ec808f00aa443c186831101b20594164800912f2017c07480a907b600e41fc87110e2a1c5c5e14039859a026c01c81d90eba1d1c52491d08137032c6fb840512c901fe0238067016e0f642ae854480bb3d447b0404787b60804175807f00ba0024138804705fe39ec179824302f6002c041809d003a059414285eb162901761ed820105d6026c135805d00160aa402a409b807e0bac1ec815d20fe072c03f83db03ea0804132826d14f606943ff83d90046021427d8e95023e08cc53c407f87b6080497f82eb07b2036c2c0809b00da00fc004827105f2027402a877b001609e407a405f81ae060202ec3d900fe05ec209404980920342009c67d01220172001c26b04de017c001830d060e004c056813b027e3f8c07881eb119903c6137826b00be000c966830d00aa004c056813b060e008c0888fe303d6041c8ba835501e22afc2468ac0820f27bc24689f281e30c34088810d00a902b61378003061a0154966826b00be008c08881070c0621e40568485023203c4065810d86764be42648aa6815b09bc0018107060e0c340e580ad15be31bc82540ad84de000c1bf8107061a4b34056853b159902b6135826f00be072c001837f060e041c43c895b061a044400980551c2a20d405680ca820f04441378003061a015418381070df6114c0a44107802609bc001830d00aa051c040c45300ed004e1eb8005079a000c009813b01120442009c003259a1bfc00283cd04de072c00990fb01020f94088401380261bbc1e68003259a1bfc13781cb060e0c346208055000a0d341479059078632bc0889061160d004e00192cd0dfe09bc0e58307061a31041e6826b25ca0dfc02f828b24b61c0432883c32432004c0f982451ee205b41c9400384de072c1358003079a001408392ff0dfe3fec373810d123620f403f814f201e418437a8110821b0f5c001410784de033c00192ff000a015437f84ee800709bc0e58107021a047400191b32066247a001c055261a048c0018d4c82470bf41778aa2823f219410081f51cbd0476048826f03960f6483d808c821b041c135826f021a0f6403fc1cb1ff61c0c00e817b1efa01fa086c10d1a9904664f8898113de25a44f9410d84de072c97f810724ca46cc0f6891f0a0e40cc83d811119b6403483083cb05120b441028156820f09bc0e580230236033c13f8ffb0dce0b941738285020a3f5442582bf022210dc1e58216820b09ac87b85050f1a092404e801c819f4994067884b020a43dc97f9057015504160e585fc819f02447ea82e104d6017c3404011a5fe09bc00883db07ae041413885710ae6008c81987d9004a0fdc06781e481eb40745288b3301ea217426482f3098e283207ac81d066d004600283d7187a04141e192ff04de00941ed8023002232c45cf852b01ea041c3a94105801a09d2008c01104dd03d627b814e80d7001408292ff04de0024011857d05f20154683806b0996008c2be82f900aa0bcc3598a0926021914599827d01ea12140f2887d22b6050a082c005004615f40828009008e158c26582ff1475041600280230afa072c7fd86e7021a20f40828ba505ee2c82086c0050d66015c055800d021a0994345410d87ae246a082c10504ca017c2659114820b1bfc08281cb000a09ac0558c4d128e0abc0dc83d702e9041600284ef00a902fe088800f174e4bb44e240b38d7e0d6204cc0b322e9010e12180990922010c13e4091812204f409f817e8123024409c800d1fc607cc096835f04b202f2048c0bf027e04e41e5800d1fc6014402a82490fb204147bb84371ffa024428591a514a904160068fe3017e01443ec849d0d6902fe09f818d07ae127406f813d027e003421a84d7004601540b782fd023e384a046c91f1a9901fe08680aa80d301a41328009038a07044e84069952a070c4ca404d8a022322023c00905f2015417582f5009900260238069001201fc25e8b6080ff011c25d80098012113403f80bf032e02345ac40bf889a011c034807f098e29cc0468b6c80ff011c034807f145213245b0407f808e132c2638a1e808f002403f804681631f646a6407f80fe0024266806a80d300940044047804a2dca004c00916e233ac034856d16b626d40118047090a42745a98f931022205c41187cb09f20e945cb8caf23ea18d437386ef0cc6180c30586cd16e5011e004806916e22d6c2268a6f008e2d9431b8ceb0ada2d4c7c9881110461984301860b24d22dca023c00916e226d40348499008e204440b88230f9602fc58c8b9716722d4a023c00916e201a47c98b52801300240238b5f0976))) (q (q (ReplayFast.packedGroup 6 0x3401640118026002c00c92ff008200a4008800a8083004c00592ff04e2014402a8005007600fc191817301ed00fe00380ee8077001c3a982b3009500b618382711ee22852014c1010182110a009c00b000a0064003802911960aec009822d00ae1134133830106fa0dfc01686ff04aa095c190810f012606e410f80610091004e00580290576004c00380190082013408b9097182648fc186803b207600fc138404d80160014003829b00520aec00980890946398c00d88cb02a604543ac88050eb62034069801c80830c44014c00b000a0b2c00c80070026007c132800d206600a400886ff091e01cc01fcb1303c900a6005800500460044014909100b23d9a014c00b0032001416580070026007c13282830022008c006802903c61f6404e84f68053001c3a98b371a95004e1eb800b8032001c005822d0046113406f801f06fa0dfc1868307036a095c2e587610256069a005c019000e002c01f8055002609c41be837f008600a40208f870fc2096c57f404180aa0ac422980c7007100a601f805500860ac4159800b002609c41be88cb0032092c00382d5005242940238039012e21bc0958bb30af622dc18b80fb0419004e01f80550016006400382650082404c20d804305660ac400983de8087001c03b4041801600fc00c80551196001c8ba82b115fe00e42fb80dd001a010201cc0070071010609b831f1ee2092201fc00b1416001c005829b05760af401f80890946011c80983de807f00641328009000e002c15d82bd05d6121401f831100a60104205800f801e029c27f88731a7901060748eb316a2473a01fc0070016232c8e3829b057604543ac88050eba1eb415e82d5214a011c04b809918162ff4251846315c20fdc0b5400b800e00fc00f802b0122002a01fc01904ca00ac00580dd0122038401f8bb3042609240218f70807f0154004800705f200dc70982b300e900ae14d802a805b001c17881f7199900a612a882c803300a4003826f007e024400c930d0dfe3f5461c40198052006401f826f0312015401680410bee1e22023c04703ee0282023c007145501060038afe807f0064137818904d608b40148055000e00fc00284530faa032c628889a807f0064137818900520154003802d056200e604f820308f100b60039174803b001c00e402980320086186826e803b36440fb8e8e8037001c54840198032001c00d826a8033008400c826f003a4bfc37f80cf1871007604880071b250066135822d0042001c14d82bf003200a4840802d20b2252400e8217094500b6135829b045a00ae887801680530064137826b0046008415f815305360dc4116800717ba09240ec888b0eb61e44014905925fe1bfc6268317000e353c02580b30ea500a600c826f000e072c046401980420afc14d826f0046001c13f8029003215847ea9265086e121410b806b017d0066840828704fe0afc06e80070a7a046c7ea81cb1ff6242437386e50dd213dc7b381e900323e7c1f6808a805309bc1358023049200a497f92e51f163cc45bb402984d608b40118153000e2f740ec875d0f5a1f2400b40218042001c055826f0c0641ec0e5891f0095002e0038055001602541588e128043001c425826e803b001c7218f650345005e0268007800e09c41378017001211341e7802900ce02dc028820105f20f6c887824b00f2139200bc8cb000e00a41388249002e0a6c003826f00520f3c09d8fe111961134129801d059200148e3802d20ce37dc01c8dad00e21d7200ec8f5000e09bc12a8141150e007200bc00704de0504014801700de01b4010831508360b64015825511ea03b2015c00700522854138402184e209bc1858a1504aa13b44bc401780aa005c002800704e209bc09d88cb00521f644224017828e04ec003804e80170aa403d40078056001c03380b704020aa40204007807e01041ec83cf039600ac183831306fe005c01f800702760a6c01180290562114c0028e1500ca2b847298a3f035e472c8258021062e40d470482550169001e183813b00560a6c1e782b9000a38540058065193e0ac4003403f8052008c015813b03960c1c189837f002e1584023842311ea0074097805f05620a7c02e803e80bf00ac09d81cb060e0c4c1bf80170052008c023842311ea00740fc812f01960a8c733805d98de1292023c3130056074c1328307051a15b41e781cb06fe005c1ec802903f204ec0e881131bfa158403284511501005e09d829b095646cc83582590d0e005a015c04700aa0c3401183cf0052019c02e802b0402017c8d983db049601e61298f610212378a02fc30d00be0f640e8808480bf0c340e58ffb0dce440c14286e51952046c011810480bb011c02b910e808f01541868023079e00a41ed84e5005b00b4887403f8f4e385201cc3cf246900a60238067016e25ec00e80cd027600e4002807f048608b446580a500520154887830d06220c0c15e8009007e10048e38df700ba345491a869d069e01e201fc26f0012019c05b897b003a04bc09d814107b2096441c884d081222041f880a709fe1e7c3a0808f01521004081402980fe02940238067016e25ec00e813b028200e41ec808f0536026c004826f0052096402f884d1e6e340c053803f09fe1e7c3a080a9818a21fa01fc13b0282452400a88e28053026c03f804700ce02dc4bd801d0276) (ReplayFast.packedGroup 5 0xa6c887800300020294023802104ca0964004804705d6002c00383031f1a0f7c2428145027e126416482e3001e0b5c10184de80430084013c001014a002c0038055004e03fc00980e3269207dc09b82c70aa62734565402780aa0754001800101460274121800b000e010409b813f07be0064132831500c609ec0184019800e311443790a5008e233444a84510635000e2008001845a002c00180c9000a006401580008033002c00180c9000a09240038a53000e002c06480051a9a0f2c016826e800700640018249022e08b414d910f0016001c186816704de095410a827b008e03fc164884109ed00661e680030492045c14d822d000e0c34137825522ea429445b9003006a1d7403881dd0071000e175800b000e015400180190492009401d802704ca1f641098009006e03fc009804501c500de003804307be0cc41a483a5167a26bc3718b4a804f4c340014019800601541e683a10492009402180130cee18c448282572599000e02a800b000e000c07f801301c64d240fb8091058e154c3ec81ed1faa021a001c249003201540ea81d7000e00f402080430c06024414f83df074a4b1402390a5116e0e6c3d28faf000609941098009004e337466a80a70e1a08aa001c2090016001c0018fcd01fa488c73581f71ac500c688c80bb0775006602a83cd0742010c0098ac9228e00641bf8ad08033002c13787d901710006005800700aa0064000401183ee4d2416382590061003600381590022003401b40498016001c02a80c90002001400cce13009207fc00c402d800e40cc0e5802c8093001c1008203006d01160fb82c68083002c70a8203002900fe1018e14807b004c021403b80aa002c33e8091269100a60058ed11e5e2cd40d44001800e0004154803680330a7c76540158016001c00082b1053e34ca009c00b056603ca005c00b0bee004c00a400b8026002c0ce800b079a004c02a8007010100560059309002a2b22009c0130802002a009c00b003209c4186802304d6092c14d83cd000e35340ac82230025006600c830d003209940e5800b000e00a41e59033005b3f5448f402980160f340038d4c803309bc00c88cb0492084c18191cf000e0af411682bb1ede0a6c00583cd059a07643ae8747010e00a40218039116e0354879402986220af4181826f04ae0954465890d09661b4c2414019801609bc1e68007004602c2009c011001a00f2008c007040207fc6ac881f1b310036003815904063c7c40f8ea88017004c02a800b000a006400380110dfe0034129824707ae02ac21c84ef003e2854022809d1125003600580110dfe004c02a8005007600fc06e83230c66)) (q (ReplayFast.packedGroup 3 0x3b7c6b28dc51dce0e6c0fb87a91cda0d0c1298e9c80070004138830d062601541e6804300262b2431685f302610006005822d0002000c064800500920a6c8878401002d000e00183110002000c005800700aa002407f930d002600440714009800202940018243080201540ea803b004a023c00383df00860e9400c8265001226a40538349068e334486c8a308007003c0008243000608b4013829b221e03fc00d8059003a099400481e703b6054c00582c90ac20bac0528303027e029c103802f03b21d6c406802101ea05b40f240219b6a00a200ec05b04dd006e00580070e9e0074519801b0066398a007c22d004e) (q (ReplayFast.packedGroup 2 0x4138830d000e000c5ee800104d6092c005805503ae002407f8013069a038c6ef839b03ee1e941638fad04a6003c1528eb508fe3d32007c00b01ce3b5c0858e9a8013000c000827106260154021829f0002074c14681d704d6001c02080910012080c2b683df132a01a41d290cb14ed00260038bdd0016) (ReplayFast.packedGroup 1 0x230016001c000826b0496000c00f8083019201f40488603000a0a6c02582530019000e0008271000601f4075800b2692005407f803e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29267 : (runProg 6 (evenMask 217) (s29267,get4 s29267 0) p29267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h46 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z5112 u120 120),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6023,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2958 113),Z7066,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4164 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1260 u17 17),(R Z5401 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨Z3115,(R Z7348 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z488 76),Z4496,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1421,(R Z5577 u112 112),Z1421,Z1421⟩,⟨(R u113 Z2528 113),Z6628,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z7647,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z692,(R Z4753 u72 72),Z692,Z692⟩,⟨(R Z1655 u94 94),(R (R Z5822 u103 103) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2719 49),(R Z6833 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z5143,Z1065,Z1065⟩,⟨Z2102,Z6080,Z2102,Z2102⟩,⟨Z3002,Z7113,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z291 102),Z4296,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1295,(R Z5436 u106 106),Z1295,Z1295⟩,⟨(R u46 Z2300 46),Z6475,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3152 127),(R Z7423 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4546,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z5634 u106 106) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6713,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7686,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4820 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5846 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2775,(R Z6890 u94 94),Z2775,Z2775⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5179 u112 112),Z1096,Z1096⟩,⟨Z2139,Z6136,Z2139,Z2139⟩,⟨(R u127 Z3049 127),Z7144,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,Z4362,Z364,Z364⟩,⟨Z1330,Z5508,Z1330,Z1330⟩,⟨(R u46 Z2354 46),(R Z6531 u94 94),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u46 Z3196 46),(R Z7567 u94 94),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4656 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1509,(R (R Z5689 u106 106) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2597 49),Z6747,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7722 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5868,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2814 63),Z6959,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4036 u72 72) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5341,Z1168,Z1168⟩,⟨(R u46 Z2155 46),Z6256,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3092,Z7305,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5540,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6583,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z7596,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4698 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,⟨Z3510,Z7766,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z926 20),Z5083,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z5983,Z1871,Z1871⟩,⟨(R u49 Z2917 49),Z6996,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5120 u106 106),Z1023,Z1023⟩,⟨Z1989,Z6031,Z1989,Z1989⟩,⟨Z2972,Z7079,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z238 65),(R Z4174 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R Z5405 u120 120),Z1267,Z1267⟩,⟨Z2245,Z6432,Z2245,Z2245⟩,⟨Z3119,Z7356,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z499 76),Z4510,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1427,(R (R Z5581 u112 112) u120 120),Z1427,Z1427⟩,⟨(R u113 Z2532 113),Z6668,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7655,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4761 u72 72) u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5828 u103 103) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6838 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,Z5147,Z1074,Z1074⟩,⟨Z2108,Z6092,Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R Z7118 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,Z4306,Z300,Z300⟩,⟨(R u18 Z1299 18),(R (R Z5481 u103 103) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u46 Z2304 46),Z6492,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u127 Z3163 127),Z7431,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4622 u103 103) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1494 u94 94),Z5638,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6720 u94 94),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3324,(R Z7692 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R Z4825 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R (R Z5850 u106 106) u120 120),Z1783,Z1783⟩,⟨(R Z2779 u38 38),Z6920,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3980 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5186,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u46 Z2143 46),Z6152,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3057 127),Z7161,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4376,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5519,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u46 Z2361 46),Z6540,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3214,Z7573,Z3214,Z3214⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4662 u106 106) u120 120),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1513,(R Z5704 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2609 49),Z6769,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7730 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z787 79),(R Z4892 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),Z5882,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2847 127),(R Z6971 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4127,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z5361,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2192,Z6276,Z2192,Z2192⟩,⟨Z3099,Z7322,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),(R Z4444 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5563 u103 103) u120 120),Z1393,Z1393⟩,⟨(R Z2479 u40 40),Z6595,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z7631,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4710 u112 112) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5744 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,(R Z6818 u94 94),Z2658,Z2658⟩,⟨Z3524,Z7836,Z3524,Z3524⟩⟩,⟨⟨Z963,Z5087,Z963,Z963⟩,⟨(R Z1894 u38 38),(R Z5987 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),Z7029,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u17 17),(R Z5130 u103 103),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2002 u40 40),Z6056,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2980,(R Z7096 u94 94),Z2980,Z2980⟩⟩,⟨⟨Z249,Z4188,Z249,Z249⟩,⟨Z1282,Z5411,Z1282,Z1282⟩,⟨(R (R Z2264 u12 12) u36 36),Z6448,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3123,Z7361,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z524 15),(R Z4526 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1436 76),(R Z5585 u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2536 113),Z6683,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z7665,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4785 u72 72),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6846,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3871,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1082 18),(R Z5171 u103 103),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2125,Z6112,Z2125,Z2125⟩,⟨(R Z3016 u106 106),(R Z7125 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1305 18),(R Z5489 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2342 u110 110),(R Z6504 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,(R Z7441 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z600 76),(R Z4632 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1501,(R Z5656 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2568 113),Z6732,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,(R Z7697 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4852 u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z5854 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2796 102),Z6929,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5191 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2147 46),Z6164,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3068,Z7166,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),Z4404,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5526,Z1364,Z1364⟩,⟨(R u46 (R Z2370 u38 38) 46),Z6552,(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7578 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4668 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1517,(R Z5726 u103 103),Z1517,Z1517⟩,⟨(R u113 Z2623 113),Z6778,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,Z7743,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4899 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1858 100),Z5942,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2870,Z6979,Z2870,Z2870⟩,Z3699⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),Z5371,(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2199,Z6304,Z2199,Z2199⟩,⟨Z3106,Z7331,Z3106,Z3106⟩⟩,⟨⟨Z478,(R Z4456 u112 112),Z478,Z478⟩,⟨Z1398,(R Z5567 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z6608,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z7635 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R Z4718 u112 112),Z671,Z671⟩,⟨Z1606,(R Z5748 u112 112),Z1606,Z1606⟩,⟨(R u100 Z2681 100),Z6823,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3540⟩,⟨⟨(R Z967 u84 84),(R Z5099 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u103 103),Z5995,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2940 113),Z7055,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R Z5135 u120 120),Z1057,Z1057⟩,⟨Z2087,Z6067,Z2087,Z2087⟩,⟨Z2989,(R Z7107 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z281,(R Z4282 u103 103),Z281,Z281⟩,⟨Z1287,Z5417,Z1287,Z1287⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6464,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u63 Z3139 63),Z7396,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4536,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5604 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z6704,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),Z7679,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4807 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5842 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,Z6881,Z2753,Z2753⟩,Z3615⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3880,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1086,(R (R Z5175 u106 106) u120 120),Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R Z6128 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z7132,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4343 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1311,(R Z5493 u106 106),Z1311,Z1311⟩,⟨Z2347,(R Z6522 u94 94),Z2347,Z2347⟩,⟨Z3186,Z7450,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z604 76),(R Z4642 u103 103),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1505,Z5662,Z1505,Z1505⟩,⟨(R u113 Z2573 113),Z6738,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z7709 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),(R Z4858 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1801 100),(R Z5859 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2801 u120 120),(R Z6935 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4024 u72 72) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5333 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2151,Z6244,Z2151,Z2151⟩,⟨Z3085,Z7295,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4412 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5535 u106 106),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6567,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7587 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4682 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1522,(R Z5733 u106 106),Z1522,Z1522⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7758,Z3491,Z3491⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5077,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5960,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6987 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,(R Z5397 u106 106),Z1241,Z1241⟩,⟨Z2212,Z6344,Z2212,Z2212⟩,⟨Z3111,Z7340,Z3111,Z3111⟩⟩,⟨⟨(R Z483 u12 12),Z4470,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u20 Z1405 20),(R Z5571 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6620,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3258 127),(R Z7641 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R Z4726 u120 120),Z688,Z688⟩,⟨(R Z1630 u24 24),Z5752,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3557⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z5107 u103 103),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u102 Z1956 102),Z6008,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2952 113),Z7060,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z986 18) 20),Z5113,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6024,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2965,Z7067,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4168,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R Z5402 u106 106),Z1262,Z1262⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3116,(R Z7350 u94 94),Z3116,Z3116⟩⟩,⟨⟨Z491,(R Z4498 u112 112),Z491,Z491⟩,⟨(R u76 Z1423 76),(R Z5578 u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2529 113),Z6656,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7649,Z3264,Z3264⟩⟩,⟨⟨Z702,(R Z4754 u72 72),Z702,Z702⟩,⟨Z1659,(R Z5823 u103 103),Z1659,Z1659⟩,⟨Z2724,(R Z6834 u94 94),Z2724,Z2724⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R Z5144 u112 112),Z1070,Z1070⟩,⟨Z2104,Z6083,Z2104,Z2104⟩,⟨Z3004,Z7115,Z3004,Z3004⟩⟩,⟨⟨(R u102 Z292 102),(R Z4298 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u18 Z1296 18),Z5441,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u46 Z2301 46),Z6476,(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨(R u127 Z3153 127),Z7424,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4550,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R Z5635 u106 106) u120 120),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6715,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3318,Z7687,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4822 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2776 u38 38),Z6891,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1105 88),Z5181,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2140,Z6139,Z2140,Z2140⟩,⟨(R u127 Z3050 127),Z7147,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4366,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5510,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u46 Z2355 46),Z6535,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u46 Z3197 46),Z7568,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4658 u106 106) u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1510,(R (R Z5690 u106 106) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6764,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7724 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4887 u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5869 u112 112) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6960 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4038 u72 72) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5346,Z1181,Z1181⟩,⟨Z2156,Z6260,Z2156,Z2156⟩,⟨Z3093,Z7306,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5541,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6584,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7611,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4700 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5738,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,Z6810,Z2652,Z2652⟩,⟨Z3517,Z7767,Z3517,Z3517⟩⟩,⟨⟨Z960,(R Z5084 u112 112),Z960,Z960⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨(R u49 Z2920 49),Z6998,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z5125,Z1025,Z1025⟩,⟨Z1990,Z6032,Z1990,Z1990⟩,⟨Z2977,Z7080,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,Z5406,Z1268,Z1268⟩,⟨Z2248,Z6438,Z2248,Z2248⟩,⟨Z3120,Z7357,Z3120,Z3120⟩⟩,⟨⟨Z502,Z4512,Z502,Z502⟩,⟨(R u76 Z1430 76),(R Z5582 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2533 113),Z6672,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z7658,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4762 u72 72),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5831 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6842,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R (R Z5165 u103 103) u106 106),Z1075,Z1075⟩,⟨Z2109,Z6095,Z2109,Z2109⟩,⟨Z3013,(R Z7119 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z302 15),Z4308,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1302 18),(R Z5482 u103 103),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2321,(R Z6495 u94 94),Z2321,Z2321⟩,⟨(R u127 Z3164 127),Z7432,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4624 u103 103) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1495 u94 94),(R Z5639 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z6721,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7694 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4838 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R Z5851 u106 106) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2787 102),(R Z6921 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3637⟩⟩,⟨⟨⟨Z88,(R Z3986 u72 72),Z88,Z88⟩,⟨Z1129,(R (R Z5187 u112 112) u120 120),Z1129,Z1129⟩,⟨Z2144,Z6159,Z2144,Z2144⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4378,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5520,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u46 Z2364 46),Z6547,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3224 u110 110),Z7575,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4663 u106 106) u120 120),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1514,(R Z5706 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z6774,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7731 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4893 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5918,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u127 Z2850 127),Z6972,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4128,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z5366 u106 106),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2193,Z6283,Z2193,Z2193⟩,⟨Z3100,Z7324,Z3100,Z3100⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1394,(R Z5564 u103 103),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z6596,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7632,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4712 u112 112) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5745,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2662 20),Z6819,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3525,Z7841,Z3525,Z3525⟩⟩,⟨⟨(R Z964 u84 84),(R Z5095 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5988 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2929 49),Z7030,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R Z5131 u106 106),Z1051,Z1051⟩,⟨Z2083,(R Z6060 u94 94),Z2083,Z2083⟩,⟨Z2981,Z7102,Z2981,Z2981⟩⟩,⟨⟨Z261,Z4258,Z261,Z261⟩,⟨Z1283,(R (R Z5412 u112 112) u120 120),Z1283,Z1283⟩,⟨(R (R Z2266 u12 12) u36 36),Z6455,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3124,Z7387,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z525 15),(R Z4528 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1439 76),Z5586,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2537 113),Z6684,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z7673,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4793 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6847,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1083 18),(R Z5172 u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z2130 u106 106),Z6120,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R Z7126 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4322,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1306 18),(R (R Z5490 u106 106) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2343 u110 110),(R Z6512 u94 94),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,(R Z7442 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4634 u103 103) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1502,(R Z5659 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2569 113),Z6735,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7702 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4854 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5856,Z1791,Z1791⟩,⟨Z2797,Z6930,Z2797,Z2797⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4018 u72 72) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),Z5192,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u46 Z2148 46),Z6166,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨Z3071,Z7170,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z423 1),(R Z4406 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1366,(R Z5528 u112 112),Z1366,Z1366⟩,⟨(R u46 (R Z2372 u38 38) 46),Z6559,(R u46 (R Z2372 u38 38) 46),(R u46 (R Z2372 u38 38) 46)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z7583 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4672 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1518,(R (R Z5728 u103 103) u112 112),Z1518,Z1518⟩,⟨(R u113 Z2624 113),Z6781,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7754,Z3465,Z3465⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z5074,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u100 Z1859 100),Z5955,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2880 u40 40),Z6980,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2203,Z6312,Z2203,Z2203⟩,⟨Z3108,(R Z7332 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R Z480 u12 12),(R Z4458 u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u20 Z1399 20),(R (R Z5568 u106 106) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2515 49),Z6611,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z7637 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u46 Z680 46),(R Z4720 u112 112),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1627 u24 24),(R Z5749 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2687 100),Z6824,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3542⟩,⟨⟨Z969,Z5100,Z969,Z969⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5996,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),Z7056,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,Z5136,Z1058,Z1058⟩,⟨Z2089,Z6068,Z2089,Z2089⟩,⟨Z2990,Z7108,Z2990,Z2990⟩⟩,⟨⟨(R u102 Z282 102),(R Z4284 u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1288,(R Z5424 u106 106),Z1288,Z1288⟩,⟨(R u76 Z2278 76),Z6472,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3140 63),(R Z7412 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4538 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1468,Z5606,Z1468,Z1468⟩,⟨Z2541,Z6707,Z2541,Z2541⟩,⟨(R u127 Z3294 127),Z7680,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4813 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5843 u106 106) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,Z6882,Z2755,Z2755⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1093 18),(R Z5176 u106 106),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2135,Z6131,Z2135,Z2135⟩,⟨(R u63 Z3030 63),Z7134,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4352,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,(R Z5495 u112 112),Z1317,Z1317⟩,⟨(R u46 Z2349 46),(R Z6524 u94 94),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u46 Z3191 46),Z7451,(R u46 Z3191 46),(R u46 Z3191 46)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4648 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1506,(R (R Z5683 u103 103) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2575 113),Z6740,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R Z7710 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4883 u72 72) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u103 103),(R (R Z5863 u112 112) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),Z5335,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2152,Z6248,Z2152,Z2152⟩,⟨Z3086,(R Z7296 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4418,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5536,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6568,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7591,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1524,(R (R Z5734 u106 106) u112 112),Z1524,Z1524⟩,⟨(R u113 Z2635 113),Z6791,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,Z7760,Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z5080 u103 103),Z917,Z917⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5968,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6989 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4158 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R Z5398 u106 106),Z1242,Z1242⟩,⟨Z2236,Z6404,Z2236,Z2236⟩,⟨Z3112,Z7341,Z3112,Z3112⟩⟩,⟨⟨Z484,(R Z4482 u103 103),Z484,Z484⟩,⟨Z1407,(R Z5573 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z6623,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7642 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u46 Z689 46),Z4730,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R Z1631 u24 24),(R (R Z5818 u103 103) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6829 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3559⟩,⟨⟨(R u20 Z978 20),(R Z5108 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1957 102),Z6011,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),Z7062,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z990 20),Z5114,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1969 102),Z6027,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2968,Z7070,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,Z5403,Z1264,Z1264⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨Z3117,(R Z7351 u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z496 76),(R Z4500 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1424,Z5579,Z1424,Z1424⟩,⟨(R u113 Z2530 113),Z6663,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7650,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R Z4756 u72 72),Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5824 u103 103) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6836 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1071,(R Z5145 u120 120),Z1071,Z1071⟩,⟨Z2105,Z6084,Z2105,Z2105⟩,⟨Z3006,Z7116,Z3006,Z3006⟩⟩,⟨⟨(R u102 Z293 102),(R Z4300 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u18 Z1297 18),(R Z5447 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u46 Z2302 46),Z6487,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u127 Z3154 127),Z7426,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4551,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z5636 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z6716,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7689 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4823 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5848 u106 106) u112 112),Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6898,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1106 88),(R Z5183 u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u46 Z2141 46),Z6140,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3051 127),Z7158,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4370,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5514 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u46 Z2358 46),Z6536,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3199,Z7569,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4659 u106 106) u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1511,(R Z5692 u106 106),Z1511,Z1511⟩,⟨(R u49 Z2606 49),Z6767,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3417,(R Z7725 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4888 u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5871 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2820 63),Z6968,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3670⟩⟩,⟨⟨⟨Z139,(R Z4046 u72 72),Z139,Z139⟩,⟨(R u88 Z1210 88),Z5350,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨Z3094,Z7320,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4438 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5559 u103 103) u106 106),Z1390,Z1390⟩,⟨(R u46 Z2467 46),Z6591,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u127 Z3248 127),Z7626,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4704,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5739 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2654 20),Z6815,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3521,Z7768,Z3521,Z3521⟩⟩,⟨⟨Z961,(R Z5085 u120 120),Z961,Z961⟩,⟨(R Z1892 u38 38),(R Z5985 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),Z7000,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3823,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1045 u17 17),Z5126,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1999 u40 40),Z6040,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2978,Z7081,Z2978,Z2978⟩⟩,⟨⟨Z244,(R Z4178 u120 120),Z244,Z244⟩,⟨Z1273,(R Z5408 u112 112),Z1273,Z1273⟩,⟨Z2254,Z6440,Z2254,Z2254⟩,⟨Z3121,Z7359,Z3121,Z3121⟩⟩,⟨⟨(R Z510 u106 106),(R Z4522 u103 103),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1432 76),(R Z5583 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2534 113),Z6679,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7659,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4764 u72 72) u112 112),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5833 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6843,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5166 u103 103),Z1076,Z1076⟩,⟨Z2121,Z6099,Z2121,Z2121⟩,⟨(R Z3014 u106 106),(R Z7120 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4310,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1303 18),(R (R Z5484 u103 103) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2338,(R Z6496 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z7434 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4626 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1496 u94 94),Z5642,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6728,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,(R Z7695 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4842 u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5852 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2788,Z6922,Z2788,Z2788⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),(R Z5188 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z6160,Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z7164,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4392 u103 103),Z406,Z406⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨(R u46 Z2367 46),Z6548,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R Z3225 u94 94),Z7576,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4664 u106 106) u120 120),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨(R u113 Z2621 113),Z6776,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7732 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4894 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5922,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6976,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3688⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4130,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),Z5367,(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨Z2197,Z6288,Z2197,Z2197⟩,⟨Z3101,Z7329,Z3101,Z3101⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨Z1395,(R Z5565 u103 103),Z1395,Z1395⟩,⟨(R u49 Z2510 49),Z6599,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z7633 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4714 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5746,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2665 20),Z6820,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3536,Z7852,Z3536,Z3536⟩⟩,⟨⟨(R Z965 u84 84),Z5096,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1905 102),Z5991,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2930 49),Z7034,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1052,Z5133,Z1052,Z1052⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨Z2984,Z7104,Z2984,Z2984⟩⟩,⟨⟨(R Z270 u38 38),Z4260,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1285,(R Z5413 u112 112),Z1285,Z1285⟩,⟨(R (R Z2268 u12 12) u36 36),Z6456,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u63 Z3128 63),Z7389,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4530,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u84 84),Z5596,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2538 113),Z6688,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z7676,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5840 u106 106) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3875,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1084,(R Z5173 u106 106),Z1084,Z1084⟩,⟨(R Z2131 u106 106),Z6124,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z7127 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),(R Z4340 u103 103),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,(R (R Z5491 u106 106) u120 120),Z1307,Z1307⟩,⟨(R Z2344 u110 110),(R Z6516 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3182,(R Z7443 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4636 u103 103) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1503,(R Z5660 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z6736,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3376,(R Z7704 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4855 u72 72) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),(R (R Z5857 u112 112) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2798 102),Z6931,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4020 u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),Z5328,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u46 Z2149 46),Z6168,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3073,Z7171,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z424 1),(R Z4408 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,(R Z5529 u120 120),Z1369,Z1369⟩,⟨(R u46 (R Z2373 u38 38) 46),Z6560,(R u46 (R Z2373 u38 38) 46),(R u46 (R Z2373 u38 38) 46)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7585 u94 94),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1519,(R Z5730 u103 103),Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R Z6782 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7756,Z3467,Z3467⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z5075,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u100 Z1860 100),Z5956,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2881 u24 24),Z6981,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5391 u103 103),Z1236,Z1236⟩,⟨Z2204,Z6316,Z2204,Z2204⟩,⟨Z3109,Z7333,Z3109,Z3109⟩⟩,⟨⟨(R Z481 u12 12),(R Z4460 u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1401,(R (R Z5569 u106 106) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6612,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z7638 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4722 u120 120),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R Z1628 u24 24),(R Z5750 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6826,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3543⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z5103,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5999,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2946 113),(R Z7057 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1059,Z5137,Z1059,Z1059⟩,⟨Z2095,Z6071,Z2095,Z2095⟩,⟨Z2992,Z7109,Z2992,Z2992⟩⟩,⟨⟨(R u102 Z283 102),(R Z4288 u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u18 Z1290 18),Z5425,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6473,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3149,Z7420,Z3149,Z3149⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4540 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R (R Z5628 u103 103) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6708,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z7681,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4815 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),(R (R Z5844 u106 106) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2768,Z6885,Z2768,Z2768⟩,Z3617⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3883,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1094 18),(R Z5177 u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u46 Z2137 46),Z6132,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u63 Z3037 63),Z7135,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4356 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1318,Z5498,Z1318,Z1318⟩,⟨(R u46 Z2351 46),(R Z6527 u94 94),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u46 Z3194 46),Z7481,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4652 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1507,(R Z5686 u103 103),Z1507,Z1507⟩,⟨(R Z2593 u82 82),Z6742,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3393,(R Z7718 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4884 u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5864 u112 112),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2808 63),Z6943,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R Z5336 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2153 46),(R Z6252 u94 94),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3087,Z7297,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4419,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5538 u112 112),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6572,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z7592,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4694 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1525,(R (R Z5735 u106 106) u120 120),Z1525,Z1525⟩,⟨(R u113 Z2636 113),Z6806,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,Z7761,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z922 20),(R Z5081 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1864 100),Z5972,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6990 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4160 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R (R Z5399 u106 106) u112 112),Z1254,Z1254⟩,⟨Z2237,(R Z6406 u94 94),Z2237,Z2237⟩,⟨Z3113,Z7342,Z3113,Z3113⟩⟩,⟨⟨(R Z485 u12 12),(R Z4488 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u20 Z1409 20),(R Z5574 u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7644,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u46 Z690 46),Z4732,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u88 Z1649 88),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2712 49),(R Z6830 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3560⟩,⟨⟨(R u20 Z980 20),Z5110,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1960 102),Z6012,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2955 113),Z7063,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z5116,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6028,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2969,(R Z7071 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z237 65),Z4172,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R Z5404 u112 112),Z1265,Z1265⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3118,(R Z7352 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z497 76),(R Z4502 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1426 76),Z5580,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2531 113),Z6664,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7651,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4757 u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5827 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6837 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,Z5146,Z1072,Z1072⟩,⟨Z2107,Z6091,Z2107,Z2107⟩,⟨Z3009,Z7117,Z3009,Z3009⟩⟩,⟨⟨(R Z294 u72 72),(R Z4302 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1298,(R Z5450 u112 112),Z1298,Z1298⟩,⟨(R u46 Z2303 46),Z6488,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u127 Z3162 127),Z7429,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4552,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R Z5637 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6719,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7691 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4824 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R (R Z5849 u106 106) u112 112),Z1782,Z1782⟩,⟨(R Z2778 u38 38),Z6900,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1118 88),Z5185,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u46 Z2142 46),Z6148,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3056 127),Z7160,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4374,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),(R Z5517 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u46 Z2360 46),Z6539,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3208,Z7572,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4660 u106 106) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1512,(R Z5698 u112 112),Z1512,Z1512⟩,⟨(R u49 Z2608 49),(R Z6768 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3418,(R Z7726 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4890 u72 72) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1853 100),(R Z5872 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2826 63),Z6970,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5359 u112 112),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2191,Z6272,Z2191,Z2191⟩,⟨Z3096,(R Z7321 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4440 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z5562 u103 103) u112 112),Z1392,Z1392⟩,⟨(R u46 Z2470 46),Z6592,(R u46 Z2470 46),(R u46 Z2470 46)⟩,⟨(R u127 Z3249 127),Z7630,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2656 20),Z6817,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3522,Z7835,Z3522,Z3522⟩⟩,⟨⟨Z962,Z5086,Z962,Z962⟩,⟨(R Z1893 u38 38),(R Z5986 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2926 49),Z7028,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u17 17),Z5127,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2001 u40 40),Z6052,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2979,Z7095,Z2979,Z2979⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1277,(R Z5409 u120 120),Z1277,Z1277⟩,⟨(R Z2263 u36 36),Z6446,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3122,Z7360,Z3122,Z3122⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨Z1433,(R Z5584 u120 120),Z1433,Z1433⟩,⟨(R u113 Z2535 113),Z6680,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z7662,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4767 u72 72),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5834 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6845,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3868,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1081 18),(R (R Z5168 u103 103) u112 112),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2122,Z6108,Z2122,Z2122⟩,⟨(R Z3015 u106 106),(R Z7123 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4314,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,(R Z5488 u106 106),Z1304,Z1304⟩,⟨Z2339,(R Z6500 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7439 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4630 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1497 u94 94),(R Z5648 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6729,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3327,(R Z7696 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4848 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5853 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2789 102),Z6927,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4002 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R Z5189 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6163,Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z7165,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4396 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z5525 u106 106),Z1363,Z1363⟩,⟨(R u46 (R Z2369 u38 38) 46),Z6551,(R u46 (R Z2369 u38 38) 46),(R u46 (R Z2369 u38 38) 46)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7577,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4666 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1516,(R (R Z5725 u103 103) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6777,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7736,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4897 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5934,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2860,Z6977,Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4134,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5369 u112 112),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨Z3105,Z7330,Z3105,Z3105⟩⟩,⟨⟨Z465,(R Z4454 u112 112),Z465,Z465⟩,⟨(R u20 Z1396 20),(R Z5566 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2511 49),Z6600,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z7634 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4716 u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5747 u112 112) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),Z6821,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3538⟩,⟨⟨(R Z966 u84 84),(R Z5098 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1906 102),Z5992,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),Z7035,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,(R Z5134 u112 112),Z1053,Z1053⟩,⟨Z2086,Z6064,Z2086,Z2086⟩,⟨Z2986,Z7106,Z2986,Z2986⟩⟩,⟨⟨(R Z272 u38 38),Z4266,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1286,(R Z5414 u112 112),Z1286,Z1286⟩,⟨(R u100 Z2276 100),Z6460,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3137 63),Z7395,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4534,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5601 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2539 113),Z6703,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),Z7677,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4806 u72 72) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5841 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2750,Z6875,Z2750,Z2750⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,(R (R Z5174 u106 106) u112 112),Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R Z6127 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z7131,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4342 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1308 18),(R Z5492 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2345 u110 110),(R Z6521 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u46 Z3183 46),Z7448,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4638 u103 103) u120 120),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R u113 Z2572 113),(R Z6737 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7707 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z4857 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),(R Z5858 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2799 102),Z6934,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4022 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),Z5329,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2150,Z6236,Z2150,Z2150⟩,⟨Z3082,Z7172,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5531,Z1370,Z1370⟩,⟨Z2401,Z6563,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z7586 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4680 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R Z5732 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2633 113),Z6783,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7757,Z3488,Z3488⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z5076,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5959,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6982 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4146,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,(R Z5395 u103 103),Z1238,Z1238⟩,⟨Z2210,Z6328,Z2210,Z2210⟩,⟨Z3110,Z7338,Z3110,Z3110⟩⟩,⟨⟨(R Z482 u12 12),Z4466,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u20 Z1403 20),(R Z5570 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2521 49),Z6619,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3257 127),(R Z7640 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4724 u120 120),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1629,(R Z5751 u120 120),Z1629,Z1629⟩,⟨Z2700,Z6827,Z2700,Z2700⟩,Z3553⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z5104,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6000,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2947 113),Z7058,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z5141 u106 106),Z1063,Z1063⟩,⟨Z2096,Z6072,Z2096,Z2096⟩,⟨Z2995,Z7110,Z2995,Z2995⟩⟩,⟨⟨Z290,Z4292,Z290,Z290⟩,⟨(R u18 Z1293 18),(R Z5427 u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2295,Z6474,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z7422,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4542 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5633 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6711,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7685,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4819 u72 72) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),(R Z5845 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),Z6889,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1095 18),Z5178,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2138,Z6135,Z2138,Z2138⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4358 u120 120),Z354,Z354⟩,⟨Z1324,(R Z5505 u112 112),Z1324,Z1324⟩,⟨(R u46 Z2352 46),(R Z6528 u94 94),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3195,Z7487,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z607 76),(R Z4654 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1508,(R Z5688 u106 106),Z1508,Z1508⟩,⟨Z2594,Z6745,Z2594,Z2594⟩,⟨Z3395,(R Z7720 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1848 100),(R Z5865 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2811 63),Z6944,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4034 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5339,Z1167,Z1167⟩,⟨(R u46 Z2154 46),Z6255,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3091,Z7304,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5539 u120 120),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z7594,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4696 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1526,(R Z5736 u106 106),Z1526,Z1526⟩,⟨Z2645,(R Z6807 u94 94),Z2645,Z2645⟩,⟨Z3496,Z7762,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z925 20),Z5082,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u100 Z1868 100),Z5978,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2912,(R Z6991 u94 94),Z2912,Z2912⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4162 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1259 u17 17),(R (R Z5400 u106 106) u120 120),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2238,Z6411,Z2238,Z2238⟩,⟨Z3114,(R Z7343 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z486 76),Z4492,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u20 Z1412 20),Z5576,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2527 113),Z6627,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),Z7646,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4752 u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u88 Z1650 88),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2717 49),(R Z6831 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3566⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z5111 u112 112),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6019,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2956 113),Z7065,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29267 ok29267)
