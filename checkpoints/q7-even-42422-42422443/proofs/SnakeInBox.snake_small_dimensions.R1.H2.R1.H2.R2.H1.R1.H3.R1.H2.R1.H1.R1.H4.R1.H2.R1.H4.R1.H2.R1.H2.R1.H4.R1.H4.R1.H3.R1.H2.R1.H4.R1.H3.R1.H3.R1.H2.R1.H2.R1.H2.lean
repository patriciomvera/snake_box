import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34743 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 7453367388276404027404) (lf 90117)) (node (lf 1237135) (lf 102265520914490) (lf 1237135) (lf 1237135)) (node (lf 11953940561512599404548) (lf 1134992876326813724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 122609506500646) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3244381) (lf 1098992668220751892) (lf 1138699)) (node (lf 1941675) (lf 131954482544752) (lf 1941675) (lf 1941675)) (node (lf 59928551661581) (lf 864791190456238134) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057856721) (lf 134153237332028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035172900632860393480) (lf 878297594512916496) (lf 114360618549290) (lf 10035172900632860393480)) (node (lf 3825639445) (lf 981863890047156240) (lf 3825639445) (lf 3825639445)) (node (lf 16443285653) (lf 1080977167783559246) (lf 16443285653) (lf 16443285653)) (node (lf 2056315) (lf 127550328922204) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 1062957271447273532) (lf 12282159239)) (node (lf 12886417588) (lf 119853210615832) (lf 12886417588) (lf 12886417588)) (node (lf 1876163) (lf 105012756185100) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 936849886690082824) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1062926485121892364) (lf 1597575)) (node (lf 12953329821) (lf 107215269396544) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 9298023799943902789678) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314408012) (lf 122606955757610) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 801731999311478822) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 1080943082922508304) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697804) (lf 981886979791339578) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577896691) (lf 1044942872669577284) (lf 16577896691) (lf 16577896691))) (node (node (lf 14027071633) (lf 1080953530431176720) (lf 936856486578520114) (lf 14027071633)) (node (lf 134152768102548) (lf 864786790262095896) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825607806998102042) (lf 122609103093823) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 6789032397843495747592) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 918841538044854318) (lf 134148203970620) (lf 10537361547)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 860261) (lf 1062972117002059788) (lf 860261) (lf 860261)) (node (lf 3187075) (lf 7748515291257270468616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 565253) (lf 3227973) (lf 8560090972305744085012) (lf 565253)) (node (lf 127005875364007) (lf 1135019267223158860) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712265) (lf 837768494790950964) (lf 1712265) (lf 1712265)) (node (lf 16980484301) (lf 1044940128856637490) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731940485) (lf 3309941) (lf 1098969576328626214) (lf 9731940485)) (node (lf 63225878454323) (lf 6862999522521609830416) (lf 63225878454323) (lf 63225878454323)) (node (lf 8191291231262545068174) (lf 927847084408291392) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681396) (lf 1044957722384859206) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161207443) (lf 112155286855704) (lf 1062950674377441336) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 918834384642424856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 122604673794056) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 8559955857719852957704) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 878307492533633076) (lf 1044942872669552708) (lf 51129237020685)) (node (lf 11658900734477227950108) (lf 7527136358968959959068) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047274567) (lf 882786897200971796) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8707908112678497615880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 1044916484390223892) (lf 11208302727)) (node (lf 860169) (lf 138551552344150) (lf 860169) (lf 860169)) (node (lf 129207314800843) (lf 9298086853637220974644) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 1098979471933562936) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239495) (lf 3383707) (lf 1098969576328888358) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 9297996761853464100880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668972421186) (lf 927853679867445324) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798647) (lf 13959422044) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 1044949475108126776) (lf 10537312403)) (node (lf 4362543157) (lf 1080969471201902616) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922204) (lf 122604674056200) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 7231889363602151653384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 981884785264377910) (lf 115462680313938) (lf 270359)) (node (lf 11806492703664705568800) (lf 927827291588378652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161895) (lf 1062972117538930708) (lf 7584161895) (lf 7584161895)) (node (lf 3440927) (lf 765688906493804556) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 8560172032700990390284) (lf 155655)) (node (lf 1318945) (lf 102265521111098) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 8855247898978539700270) (lf 15369609413) (lf 15369609413)) (node (lf 16846250155) (lf 122606687322150) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033287691) (lf 3318163) (lf 765703200144965670) (lf 5033287691)) (node (lf 1433647) (lf 138551552344184) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1080963973643943990) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248952553) (lf 1004411581708681284) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 837759150552727568) (lf 9003056036550084984874) (lf 1224996691971768328)) (node (lf 7852236853) (lf 1134986279256850448) (lf 7852236853) (lf 7852236853)) (node (lf 12618104422856248672326) (lf 1080983764853325914) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332411) (lf 134148203995228) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 89620667629596) (lf 111056849027132) (lf 31337759285257)) (node (lf 33539064422427) (lf 131948912312344) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 1004410478438940684) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 9002839845076273135624) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3277117) (lf 6789149498030877360148) (lf 1335443)) (node (lf 1400995) (lf 107215269593152) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 927837187193028654) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873101) (lf 1098971775352168490) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42333143965709) (lf 3309933) (lf 828753597075750950) (lf 42333143965709)) (node (lf 1581231) (lf 6862891436130552741904) (lf 1581231) (lf 1581231)) (node (lf 61028197556295) (lf 1080966173204283450) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 8560199075189475590194) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 95665565057048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868874) (lf 630578720997998600) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019261) (lf 936825697433911304) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 936859786321412164) (lf 14698111123)) (node (lf 35738222026781) (lf 810733701276532764) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 9002893888271801679880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 7305739396888977145876) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1080977173353726030) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 105015708975160) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3424633) (lf 8560172046994641551398) (lf 10537246853)) (node (lf 11289920815357227335731) (lf 810727104206766096) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027448525) (lf 105561170034752) (lf 14027448525) (lf 14027448525)) (node (lf 16980549875) (lf 122609506795594) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 13086933016) (lf 882806688208945208) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 864793387331960856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406604316) (lf 891787499385962504) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 140754468946164) (lf 6789149491433807593480) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127537679366701088780) (lf 981891933230809140) (lf 9003056050843736145988) (lf 85837127537679366701088780)) (node (lf 516155) (lf 864776896805077020) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004413777510744084) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 7748515297854340235284) (lf 11208417415)) (node (lf 32438747488267) (lf 1080983770423492698) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634004080183119200394) (lf 981883681256456244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 122608834625596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3506559) (lf 828755793951522858) (lf 9731956871)) (node (lf 3825639475) (lf 864770299735310352) (lf 3825639475) (lf 3825639475)) (node (lf 16309248211) (lf 1135019264605601868) (lf 16309248211) (lf 16309248211)) (node (lf 135805928259766) (lf 127558315802728) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 1044936275599786040) (lf 12147990677)) (node (lf 8120639541) (lf 112155958018072) (lf 8120639541) (lf 8120639541)) (node (lf 1585337444088922144) (lf 1062924286098661384) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 8560054936911655288840) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1080963977066709046) (lf 134154378182748) (lf 221199)) (node (lf 1597507) (lf 85768350122012) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 1004396186532397094) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 7453313345080875483148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 909804096717406220) (lf 1106053)) (node (lf 6509830173) (lf 918841539252813888) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 7527109347266800336942) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 1098983323579875366) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3473761) (lf 7748398214159633039398) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 819734300642705424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 864793389479493690) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 122609506746436) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 918841536031588368) (lf 9002839868166017318962) (lf 9731956873)) (node (lf 134702591025331) (lf 918820090991050776) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1135026961187274842) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1062977070374420584) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 810743601377476654) (lf 13959397436) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 1135039055815114776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 945832893937762316) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 114358336585736) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 747678908178284564) (lf 1409359877)) (node (lf 160535408967684) (lf 112161125482572) (lf 160535408967684) (lf 160535408967684)) (node (lf 1630345) (lf 6863008549512073887796) (lf 1630345) (lf 1630345)) (node (lf 15906726093) (lf 122607492366386) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797112474236461066) (lf 3408241) (lf 882796790993616934) (lf 9887797112474236461066)) (node (lf 1581201) (lf 8043483056850111528976) (lf 1581201) (lf 1581201)) (node (lf 114912858300615) (lf 918839882871832640) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 1004413780866187334) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 107214061027352) (lf 1098992670234017842) (lf 3422773267)) (node (lf 101717107957911) (lf 918833285130780696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1004384089891045384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 6124985639985762959368) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 945870284111102020) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 819740900531290140) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 114358336847880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 8707691946493453205524) (lf 2617319431)) (node (lf 466983) (lf 119859854393430) (lf 466983) (lf 466983)) (node (lf 99739700883462732043010058) (lf 918833285802065972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 1004411580903374904) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 3539321) (lf 9002920926362240368678) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 7084369458605781860368) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448465) (lf 9298140903429819285568) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 1044946177043005514) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 13087014936) (lf 936857586492817464) (lf 29139004497941)) (node (lf 31339772813337) (lf 1080966172666970136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 1004413776705437704) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 936839991085285384) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 1080962874132160564) (lf 114362766032970) (lf 88521223348365)) (node (lf 1564859) (lf 7600977378459460927516) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 105013293318164) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 6789149493632830849036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3539287) (lf 9002893894868871446548) (lf 1122313)) (node (lf 1342130966965346314) (lf 1135026965952036954) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51132458688581) (lf 1080962874132398132) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 12818546748) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 105564055560256) (lf 882798990016872490) (lf 11745222791)) (node (lf 33538661834773) (lf 918813495263854608) (lf 33538661834773) (lf 33538661834773)) (node (lf 2007251) (lf 9298140910026889052236) (lf 2007251) (lf 2007251)) (node (lf 70926621122617) (lf 134155385569396) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1677910035) (lf 864780749122306076) (lf 9003056044246666379320) (lf 1677910035)) (node (lf 66524816023577) (lf 112158239719448) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 7231925392399170682888) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 918836589504331834) (lf 1062977062656868444) (lf 1319063)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 860288695038050342) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 8560117989505461846028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1044949472155336716) (lf 1597573)) (node (lf 4362346513) (lf 107215269314624) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 7600923345159537033262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 1004410480452206634) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3162467) (lf 801731997163995174) (lf 13624270987)) (node (lf 11745452199) (lf 927820693310210064) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 918836585008037946) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896947) (lf 107764958068804) (lf 7986896947) (lf 7986896947))) (node (node (lf 114909770817677) (lf 981874338628845584) (lf 97862709379122) (lf 114909770817677)) (node (lf 134152768102578) (lf 1080949679992307736) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398212635) (lf 1135039055815180400) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1099008059235991647) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 878304193596047406) (lf 115454895603772) (lf 3959660571)) (node (lf 138001260109979) (lf 8043564128240474112028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 122604942491660) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1062924286098374664) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 106501) (lf 3506497) (lf 936842190913880084) (lf 106501)) (node (lf 30239724199943) (lf 112163273048140) (lf 30239724199943) (lf 30239724199943)) (node (lf 1908933) (lf 7084387492795500675124) (lf 1908933) (lf 1908933)) (node (lf 16980517101) (lf 122609506598962) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3506545) (lf 945847186716327974) (lf 9731940491)) (node (lf 131954281660560) (lf 9297861653864642740240) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405666967695) (lf 918839885153534016) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867109) (lf 108858027245638) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 105564055535640) (lf 882806686598266936) (lf 10403094675)) (node (lf 135802102669463) (lf 1080962874132037656) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 860288693024784392) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 666607515668217864) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477269) (lf 1135014320159031342) (lf 1098992671441977412) (lf 33537319477269)) (node (lf 68723570810909) (lf 837755299040804892) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611204) (lf 81368088805396) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326221) (lf 945830694713180168) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 909808493555843092) (lf 4764917767)) (node (lf 7046897703) (lf 131954482479190) (lf 7046897703) (lf 7046897703)) (node (lf 129206509478091) (lf 918833288083767348) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 1004418177973239864) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3416479) (lf 1098992669428711462) (lf 3154255887)) (node (lf 102816619585683) (lf 7084387473004291375120) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080978823360118928) (lf 1080969471739166784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 10939727896) (lf 8707773031077955321912) (lf 10182836929063844724740)) (node (lf 66524816023607) (lf 927847081589604376) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 9002758780282980319240) (lf 1007727) (lf 1007727))) (node (node (lf 87971467575436) (lf 1135014320561684532) (lf 1044946171204436042) (lf 87971467575436)) (node (lf 11806208975238779568160) (lf 8855355975473992138780) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 936839991353720844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677860873) (lf 3473755) (lf 8707773011286746021908) (lf 1677860873)) (node (lf 15772115115) (lf 13087211616) (lf 15772115115) (lf 15772115115)) (node (lf 51132458688525) (lf 9298239976024551850036) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192107241) (lf 127556167467068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 107212047581200) (lf 936856486041649194) (lf 1187857)) (node (lf 64324987412501) (lf 927820694518611984) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443400341) (lf 9298239989218691383372) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 1044957723190165586) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659603) (lf 927848736091652124) (lf 114362363183164) (lf 5838659603)) (node (lf 105565532897460) (lf 113257751363608) (lf 105565532897460) (lf 105565532897460)) (node (lf 13060808272824844976194) (lf 1004393985764278284) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1958111) (lf 8560090965708674318344) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 102265520832570) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 85769960816668) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 882796792805621798) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244331) (lf 114358605021196) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 936856484028383244) (lf 155653)) (node (lf 1826967) (lf 107214866743354) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 6862999539014284247086) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3277149) (lf 1044916484390486036) (lf 2885787659)) (node (lf 15906201741) (lf 1135039058432458864) (lf 15906201741) (lf 15906201741)) (node (lf 59929625468941) (lf 864791192066850870) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177961) (lf 134148203995196) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 810737552788455440) (lf 1044949474168602666) (lf 1224988445433233416)) (node (lf 7852204085) (lf 9298140877041540218896) (lf 7852204085) (lf 7852204085)) (node (lf 134154513055892) (lf 119853210615894) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615731) (lf 127558314950748) (lf 8389615731) (lf 8389615731))) (node (node (lf 100065692762246) (lf 89620667432988) (lf 1098986069003108412) (lf 100065692762246)) (node (lf 1531963) (lf 1080983764853276696) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 122604942229516) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 828737104401334280) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8707908114877520871436) (lf 1204363)) (node (lf 12953329809) (lf 1080969474624847936) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 918829987938271278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788191944845590604) (lf 1044940128319766570) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3178861) (lf 8707664934791293583398) (lf 1155085)) (node (lf 96218744414351) (lf 79172890460176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1080966172667281466) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 1044957722250641476) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 1080971122617221136) (lf 7748515314347014651954) (lf 7674566190327676371080)) (node (lf 1499191) (lf 918829986595848216) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 127558314950719) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 630578718649188360) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 1062977062656868412) (lf 12550643867)) (node (lf 1126004372998013082) (lf 7084360458003596869660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 882780299929878536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9002812830075578630164) (lf 9463472261)) (node (lf 127005338427527) (lf 113262784593998) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638077577) (lf 9297996781644673400884) (lf 15638077577) (lf 15638077577)) (node (lf 9298240007368016167116) (lf 1044957721042681906) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537279629) (lf 3342709) (lf 7453367402570055188518) (lf 10537279629)) (node (lf 32439284424723) (lf 7084360451406527102992) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297806) (lf 9298086860234290741312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316468) (lf 1062958370959122502) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013756563) (lf 112163272884248) (lf 1098979471933276216) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 100062001020952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 882810539452432392) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8707529810309797806088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 927848737702264884) (lf 1062957271447470148) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 7600923335263932383260) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274535) (lf 1004410478975811604) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 9003056017858387312648) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 1098959680723976212) (lf 13355786375)) (node (lf 7046897673) (lf 119857706958938) (lf 7046897673) (lf 7046897673)) (node (lf 120410416439435) (lf 98962489655348) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 1099000916973879352) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3408255) (lf 8707908129171172032550) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 7527136352371890192400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470404365078690807826) (lf 981896874993303628) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 14966980700) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 878297595318222876) (lf 1062963873617641528) (lf 12147925139)) (node (lf 35737953542169) (lf 105561169854488) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348640) (lf 1044940126038065160) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 7453250292487068925960) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 981891933365026870) (lf 1098993771758911570) (lf 270351)) (node (lf 12953526433) (lf 8855364982673246896156) (lf 12953526433) (lf 12953526433)) (node (lf 8121032807) (lf 1098983322371915796) (lf 8121032807) (lf 8121032807)) (node (lf 3473695) (lf 801717703512834060) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 8707745985290935238668) (lf 155659)) (node (lf 2214830105) (lf 107214866939962) (lf 2214830105) (lf 2214830105)) (node (lf 1876165) (lf 810743598491795502) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 3375457) (lf 7231889380094826070054) (lf 5033385995)) (node (lf 25841409253391) (lf 702640708586242064) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 1135007169977974838) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145169) (lf 909834883244310596) (lf 16175145169) (lf 16175145169))) (node (node (lf 79724190736521) (lf 864780748316999696) (lf 828760191998033970) (lf 79724190736521)) (node (lf 64325524299797) (lf 810733698323546136) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248672278) (lf 119854821277786) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 134155384815708) (lf 8255266907) (lf 8255266907))) (node (node (lf 84626873552489231146975240) (lf 107212853674012) (lf 1044946171204288572) (lf 84626873552489231146975240)) (node (lf 67624059232299) (lf 8053850136) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 1004413776973873164) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 882780298319200264) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3309885) (lf 747678906030800916) (lf 1597587)) (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 1712327) (lf 927837188803641390) (lf 1712327) (lf 1712327)) (node (lf 16175177963) (lf 860288695843356722) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 8560118003799113007142) (lf 9887580933094851559428)) (node (lf 1433745) (lf 7084252365015470014480) (lf 1433745) (lf 1433745)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 89620666875928) (lf 114361155420210) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1135002771930857496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 1004379691844468744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558109) (lf 630578720796672008) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627467) (lf 95668451147822) (lf 909834883042984004) (lf 12550627467)) (node (lf 68723839311931) (lf 8855247889082935050268) (lf 68723839311931) (lf 68723839311931)) (node (lf 958565) (lf 1004393986301149204) (lf 958565) (lf 958565)) (node (lf 3293443) (lf 936859782294880264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 936849887495389204) (lf 13221601413)) (node (lf 1035923583015338118) (lf 113262784872526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 864790092555223092) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 122607895019576) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 3449251) (lf 8707745999584586399782) (lf 112710479093893)) (node (lf 11289920813158069854226) (lf 8855247882485865283600) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132505178595533) (lf 1135012667535835200) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104664576181) (lf 1004418179181199434) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 119857706909720) (lf 8560172056890246201400) (lf 1220629)) (node (lf 1515577) (lf 918836583665713176) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1004411577682149384) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468946156) (lf 747672308961034248) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 85837127663781805736280084) (lf 98966986031156) (lf 9003074065242245660740) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8855301932278463594524) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 114359142178836) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 936830095748923404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 882786896999645204) (lf 13355901063)) (node (lf 58827831894059) (lf 119857707155546) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 8855419039062914973748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 13959422012) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3539327) (lf 936849888971784234) (lf 13892722831)) (node (lf 31339638579221) (lf 8855301925681393827856) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 981896875395989580) (lf 14698569875) (lf 14698569875)) (node (lf 66528440393833) (lf 129756331606111) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925125) (lf 878301993364799516) (lf 1062950674377703480) (lf 12147925125)) (node (lf 66524279119897) (lf 981896874993221656) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 1098983321566609416) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8707628889501600137224) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1135007172595253302) (lf 1062977069367787624) (lf 188431)) (node (lf 565315) (lf 1080949679992782876) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 860285396503117862) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227941) (lf 936849886958518284) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 8560199054298754662412) (lf 1138821)) (node (lf 2214797329) (lf 927847087293972544) (lf 2214797329) (lf 2214797329)) (node (lf 56630687883271) (lf 837765194645454894) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129722712141) (lf 1099000915765919782) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476770955) (lf 3490145) (lf 765703202292449318) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 837748699420622864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 8855301948771138011194) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251))) (node (node (lf 14026940559) (lf 927848735286345744) (lf 882803388063383602) (lf 14026940559)) (node (lf 134702322573461) (lf 927827290380009496) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978131) (lf 131949449314400) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 1099005865245966440) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 878300895061114926) (lf 127557308317756) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 138546787581976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 945830694041911304) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 73733) (lf 3408193) (lf 8560036929110215540756) (lf 73733)) (node (lf 1368103) (lf 112163272966220) (lf 1368103) (lf 1368103)) (node (lf 1712325) (lf 7084369478396991160372) (lf 1712325) (lf 1712325)) (node (lf 132507057823949) (lf 882810542271004722) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797112474035109892) (lf 3441009) (lf 891803990382575654) (lf 9887797112474035109892)) (node (lf 1974465) (lf 702640713149677584) (lf 1974465) (lf 1974465)) (node (lf 131405666967755) (lf 8043699256020504772672) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 114362497622086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 107214463729688) (lf 1044932977064902706) (lf 5570256915)) (node (lf 135802102669491) (lf 927840484519739416) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817037) (lf 1004393985495842824) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 6272559592575707807752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 95668451344430) (lf 114362363379780) (lf 1286173)) (node (lf 35738221977629) (lf 819740902141902876) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 1004400583371014164) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1044949471886901256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 319497) (lf 10939531350) (lf 319497) (lf 319497)) (node (lf 99740291179273090748661770) (lf 8043699249423435006004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 114362028589112) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3187075) (lf 114360350113830) (lf 1171471)) (node (lf 133602945179827) (lf 819734303461523472) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595473) (lf 1080969471202164800) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549813) (lf 1044946171204460618) (lf 16980549813) (lf 16980549813))) (node (node (lf 83417800140907063963435012) (lf 131952334995480) (lf 936859785516105784) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 102262634922008) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 114362028195848) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 747672311108517896) (lf 1056887) (lf 1056887))) (node (node (lf 720662262378037388) (lf 98966986227764) (lf 1044949476316086346) (lf 720662262378037388)) (node (lf 1564855) (lf 918820091662532636) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 81370236551188) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 747674507984289804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 936859783100186644) (lf 13745036271623)) (node (lf 12550791339) (lf 131952334995552) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 98964100350004) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 6376095804) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 112161125400643) (lf 909820588183748650) (lf 13892706439)) (node (lf 64325524299827) (lf 8855355968876922372112) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728661) (lf 1080976068271931468) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 115461539463250) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 878307490923020316) (lf 9003074058645175894072) (lf 1677910023)) (node (lf 8120639513) (lf 1135019264605519896) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 936846588155150344) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 918841538850160698) (lf 1099005860212703324) (lf 1319055)) (node (lf 1614019) (lf 981870488727535644) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1004403883113906214) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1062963870664851468) (lf 1138823)) (node (lf 6509830161) (lf 981890282822516800) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 864786792409727022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630988) (lf 114360618573866) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3309923) (lf 7231925408891845099558) (lf 11476885643)) (node (lf 11745452175) (lf 79170608758800) (lf 11745452175) (lf 11745452175)) (node (lf 1062963875027697860) (lf 8855355991966666555450) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8255332435) (lf 107758515617860) (lf 8255332435) (lf 8255332435))) (node (node (lf 14026940557) (lf 981891930814890000) (lf 1044932977064640562) (lf 14026940557)) (node (lf 1098979476296319124) (lf 85769960259608) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626072694859) (lf 122605479125012) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1099008066416705644) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 864786796906020910) (lf 1044950569250865212) (lf 6107144219)) (node (lf 138001260044443) (lf 783712103512260636) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1044940126306500620) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 1098953083654209544) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 6789203541226405904404) (lf 4630618117)) (node (lf 56628540203047) (lf 1080976071694614604) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613961) (lf 7527109350565335220276) (lf 1613961) (lf 1613961)) (node (lf 16175177933) (lf 945860937054306354) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537246859) (lf 3539313) (lf 91265639612454) (lf 10537246859)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 9298077853035035983936) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 122608834805830) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 105557613084696) (lf 114361557811256) (lf 12013707411)) (node (lf 100617327796375) (lf 98964099989528) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 1004403881100640264) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 7231790284410349322248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521685) (lf 837768497676632116) (lf 945863680062013508) (lf 51129505521685)) (node (lf 11658630518499585720348) (lf 8855274910680699322396) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892455) (lf 105013293056020) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 9002956938666584981512) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 114359141892116) (lf 4765048839)) (node (lf 7046750217) (lf 10939727958) (lf 7046750217) (lf 7046750217)) (node (lf 113813212455051) (lf 9298077846437966217268) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 105015709237304) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3506557) (lf 8707809049979369701414) (lf 5301739535)) (node (lf 133603213631667) (lf 837748701299949584) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 9298239982621621616704) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1099000918181838922) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 13087211544) (lf 9002920936257845018680) (lf 10182836931262867980292)) (node (lf 3825655833) (lf 105558888153112) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 6567806576947399835656) (lf 974959) (lf 974959))) (node (node (lf 86321998758028) (lf 837769597188259894) (lf 1062960569982353482) (lf 86321998758028)) (node (lf 11806492703664705601592) (lf 918820093944234012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1044957719029415956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 747674510131773452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 114359142154260) (lf 9731907719)) (node (lf 15771984011) (lf 138549404860512) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710733) (lf 1135006070466347060) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 127558314950716) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 882798991627550762) (lf 9346855575561)) (node (lf 4094107701) (lf 79171280355344) (lf 4094107701) (lf 4094107701)) (node (lf 2007237) (lf 1135019264605880396) (lf 2007237) (lf 2007237)) (node (lf 13872496543863466164280) (lf 1062972121699680338) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838659591) (lf 89620667351068) (lf 945863679390810172) (lf 5838659591)) (node (lf 105565532897460) (lf 1135020364117164056) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 860285394758287372) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 107214866661434) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 1134992876326617116) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 1004410480183771174) (lf 16040960235) (lf 16040960235)) (node (lf 3260715) (lf 945832893065166860) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 7748515293456293724172) (lf 548869)) (node (lf 1564815) (lf 1080966176089964602) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 7084360467899201519662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3293533) (lf 1062930883168403476) (lf 5033271307)) (node (lf 1941645) (lf 1135039060579942512) (lf 1941645) (lf 1941645)) (node (lf 12249124504285601153036) (lf 918834385984782390) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952557) (lf 134155384815676) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784716) (lf 878300893047848976) (lf 1062963872678117418) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 1080943082923098128) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 138546787385430) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 129749620613212) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 107212853477404) (lf 1044943972181000252) (lf 13745439023113)) (node (lf 33539064487979) (lf 119854821228568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8560117987306438590472) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3178813) (lf 9003056020057410568204) (lf 1335435)) (node (lf 105563922071696) (lf 1080971125838446656) (lf 105563922071696) (lf 105563922071696)) (node (lf 14027382981) (lf 8855355985369596788782) (lf 14027382981) (lf 14027382981)) (node (lf 13429788193594314358860) (lf 1044957720505810986) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559947) (lf 3244397) (lf 828753594928267302) (lf 15944059559947)) (node (lf 131403384971431) (lf 1134986279256260624) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027648652) (lf 102262635233338) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 89619862323216) (lf 882803389674061874) (lf 1204243)) (node (lf 31339772796967) (lf 927837185984806936) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 127556167467103) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 7231754255613330292744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 107214061355054) (lf 1099005860212703292) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 7527082315773431414812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1098955282677751820) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 828743699323617300) (lf 10000343173)) (node (lf 127005875298439) (lf 113260637192270) (lf 127005875298439) (lf 127005875298439)) (node (lf 1908873) (lf 7527136372163099492404) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 3252619) (lf 936856485773213734) (lf 112710479126669)) (node (lf 63225878470707) (lf 7527082309176361648144) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092566125265038) (lf 981890277923536960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 1098987168514957382) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161240211) (lf 113262784528408) (lf 7453367412465659838520) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 100063611633688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 882780300131205128) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975724) (lf 9002677715489687502856) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569869) (lf 107214464008244) (lf 1098986069003305028) (lf 51131384569869)) (node (lf 1564735) (lf 864776896133988380) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 6124985642184786214924) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 7453367392674450538516) (lf 11208351879)) (node (lf 1333122668064718856) (lf 119859854442586) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634058124478226456770) (lf 1080962874132316212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 107764957872188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3441023) (lf 9003056034351061729318) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 7600923328666862616592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512451469747699730) (lf 112156629188684) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 127557309030504) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 810737553593761820) (lf 1098992670636671032) (lf 99516339626117)) (node (lf 66524816023605) (lf 1135012667535654936) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 1044909887320743944) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 936842190108573704) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 100066497658934) (lf 127557308317788) (lf 778273)) (node (lf 17248559289) (lf 927827293198991388) (lf 17248559289) (lf 17248559289)) (node (lf 8121098345) (lf 1099000914557960212) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 828739301277106188) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3227955) (lf 9002893890470824935436) (lf 548875)) (node (lf 2214830097) (lf 1135009371618508858) (lf 2214830097) (lf 2214830097)) (node (lf 1613957) (lf 9297969756748374245422) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 1062954526560845862) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3408225) (lf 7453250308979743342630) (lf 5033517067)) (node (lf 61026049810471) (lf 783705503086870544) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 7527136375461634375738) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248952529) (lf 1004413780731969604) (lf 17248952529) (lf 17248952529))) (node (node (lf 9731956877) (lf 878307490117713936) (lf 936849889508655154) (lf 9731956877)) (node (lf 7852171285) (lf 837755296490422296) (lf 7852171285) (lf 7852171285)) (node (lf 12618104422856248573974) (lf 1135026961187078234) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 1062977068226936936) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 1134996726765027356) (lf 1062960569982206012) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 138546787385368) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 114358605307916) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 891787497708158984) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3326269) (lf 7231871355800711905300) (lf 7158066364012550996100)) (node (lf 434181) (lf 1135014321366990912) (lf 434181) (lf 434181)) (node (lf 14027382921) (lf 1080959575597514798) (lf 14027382921) (lf 14027382921)) (node (lf 139104127639757) (lf 1004403883919212594) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 8707691956389057855526) (lf 81000833945388945089052676)) (node (lf 1974447) (lf 7526974222785304559632) (lf 1974447) (lf 1974447)) (node (lf 12322920488879339945998) (lf 1135009369001230394) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 107212852920344) (lf 1044949474705473586) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 819754091852234776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 860268901815189512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889492573) (lf 8559919828922833928200) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111115) (lf 107214061436974) (lf 8560199085085080240196) (lf 14698111115)) (node (lf 33539064504349) (lf 810733702887145500) (lf 33539064504349) (lf 33539064504349)) (node (lf 827461) (lf 860280997248581652) (lf 827461) (lf 827461)) (node (lf 3318163) (lf 909801897694150664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882786900221427845) (lf 3260743) (lf 828743701471100948) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 1135020368882270286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 9298023803242437673012) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 882810542673657912) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758472325) (lf 3473785) (lf 9002893904764476096550) (lf 13758472325)) (node (lf 11289920815357093109778) (lf 810727105817378832) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 114912858316945) (lf 981890278326222912) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662517) (lf 111057050501194) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944596496403) (lf 119859854393368) (lf 8707746009480191049784) (lf 15944596496403)) (node (lf 35737953558581) (lf 927843783054671896) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788972978204) (lf 909832137216704520) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105000128748) (lf 7231871349203642138632) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 85837127663781805736280076) (lf 107214464090164) (lf 909835982554611782) (lf 85837127663781805736280076)) (node (lf 516143) (lf 864776898415689756) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 122609506353172) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 6272640659568023879692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 8560172037099036901396) (lf 13356032135)) (node (lf 1342130966965370923) (lf 119859854639194) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478159274122) (lf 981883682867068980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 115461539381308) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 89619861889040) (lf 8560118005998136262698) (lf 11745222795)) (node (lf 64325255864371) (lf 864770301345923088) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 8855419052257054507084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393785) (lf 129757339058284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 810733704834072708) (lf 837759151358033948) (lf 1098979471933538360) (lf 810733704834072708)) (node (lf 4362543129) (lf 112156629106712) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 1098953083654496264) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 6789203534629336137736) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 1099005866386817128) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1134992876326535196) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 801731999512805414) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 7748461250260765179916) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 8707773006888699510796) (lf 1204357)) (node (lf 4362346521) (lf 927848738507571264) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 837765196256067630) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 122606955495466) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3514795) (lf 8560054953404329705510) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 864770297587499024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 864793391090106426) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679219) (lf 945863680263340100) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 89619862044688) (lf 909824986230259762) (lf 9731940489)) (node (lf 134702591025301) (lf 981870486713761816) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278171) (lf 1135039055815114848) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 1099005860212703327) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 819750800632234030) (lf 129756331606076) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 6641611578635998052380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 105012756447244) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 74772965195784) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 6789167512429386874900) (lf 4630585349)) (node (lf 3691372583) (lf 981896882039767116) (lf 3691372583) (lf 3691372583)) (node (lf 15638077637) (lf 819754096281436212) (lf 15638077637) (lf 15638077637)) (node (lf 16175177957) (lf 1004410480989077554) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797112474236461060) (lf 3457393) (lf 909818389160493094) (lf 9887797112474236461060)) (node (lf 1974417) (lf 8855139796094808195088) (lf 1974417) (lf 1974417)) (node (lf 114912858300559) (lf 918839883542921280) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 122609506762822) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 102265520603160) (lf 1098976173398655026) (lf 5570453523)) (node (lf 101717107859607) (lf 981883680853491736) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 860285394489851912) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 6567707497755597504520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 107214061633582) (lf 1044949475913433156) (lf 33537051025429)) (node (lf 68723839311925) (lf 7084387479601361141788) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 860288693830090772) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 1062963870396416008) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 882786895388966932) (lf 2617368583)) (node (lf 860199) (lf 13087014998) (lf 860199) (lf 860199)) (node (lf 99740291233316286277107722) (lf 918833286473154612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 122609506648120) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3375485) (lf 1044949473900167206) (lf 1140973579)) (node (lf 102816485367955) (lf 8855256889685120040976) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948557) (lf 105561170116672) (lf 16174948557) (lf 16174948557)) (node (lf 16443547829) (lf 1044957722653294666) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 131948912074776) (lf 909828285973217336) (lf 10182728842672787832836)) (node (lf 4362543159) (lf 1135009369000722456) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 114358336872456) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 8560036922513145774088) (lf 1056879) (lf 1056879))) (node (node (lf 720662262378037388) (lf 107214464286772) (lf 1062963874825601098) (lf 720662262378037388)) (node (lf 1564847) (lf 8043699236229295472668) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 122605479362580) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 7231871351402665394188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1140924423) (lf 3391835) (lf 909808494763917332) (lf 1140924423)) (node (lf 15772016811) (lf 131954482479200) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1135006070466150452) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 14966030396) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 10939531331) (lf 1044928579018129450) (lf 13892968591)) (node (lf 3557187605) (lf 918813496874467344) (lf 3557187605) (lf 3557187605)) (node (lf 16443400389) (lf 112158239883340) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515496) (lf 1044950575089516626) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 918823944650850332) (lf 891820483057057852) (lf 3691192343)) (node (lf 106115288719541) (lf 113256140750872) (lf 106115288719541) (lf 106115288719541)) (node (lf 843843) (lf 1004384090159480844) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 7748434226463977652232) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 927843788759089210) (lf 1099008059235991644) (lf 1564833)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 105014501015590) (lf 8255266891) (lf 8255266891)) (node (lf 3424553) (lf 9002839847275296391180) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1098992667683880972) (lf 1204359)) (node (lf 6510092321) (lf 981891934036115520) (lf 6510092321) (lf 6510092321)) (node (lf 15503843527) (lf 8855301942174068244526) (lf 15503843527) (lf 15503843527)) (node (lf 13429788193594314408036) (lf 1004418177033715754) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3342691) (lf 7453286337776762372134) (lf 13624369291)) (node (lf 16040452267) (lf 981863889643962384) (lf 16040452267) (lf 16040452267)) (node (lf 936861435992506508) (lf 918836586618650682) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255332403) (lf 122608700588100) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715081) (lf 89619862126608) (lf 1062947375842558002) (lf 10805715081)) (node (lf 1098979476296319124) (lf 1134992876326060056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 122606687084582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 5460866824533992112136) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 127550328897596) (lf 6107389979)) (node (lf 855786745484361882) (lf 783712105122873372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 1044957718492545036) (lf 7852597349) (lf 7852597349)) (node (lf 141304157569216) (lf 7453367386077380771848) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 172037) (lf 3547567) (lf 801722101559345172) (lf 172037)) (node (lf 10847144912193109417990) (lf 112161125761100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15637979273) (lf 837768493180338228) (lf 15637979273) (lf 15637979273)) (node (lf 16980484325) (lf 1004418177570586674) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 3178869) (lf 1044926379994873894) (lf 13758472331)) (node (lf 32439284441139) (lf 783705505771405328) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 927847082797678656) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681444) (lf 1044943978019749958) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 107215269134360) (lf 101161244262456) (lf 14161191059)) (node (lf 135801968418983) (lf 1135006070465789976) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 74771019038728) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 936830095480487944) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521677) (lf 878304193998700596) (lf 8560235113882099269700) (lf 51129505521677)) (node (lf 11658900736126696767540) (lf 837755300651417628) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449944167) (lf 122605479100436) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 1044909887320719368) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 945837291111677972) (lf 9597689991)) (node (lf 466953) (lf 13087211606) (lf 466953) (lf 466953)) (node (lf 129207314784459) (lf 927840485727911988) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 1044940129259290680) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 3539325) (lf 1044926379995136038) (lf 3154239499)) (node (lf 6863008549520194945170) (lf 837748701971038224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 1135012667536113728) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 115462680338514) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931263069331460) (lf 138549404860440) (lf 945870283305795640) (lf 10182836931263069331460)) (node (lf 8120639543) (lf 981890277923356696) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 105012488011784) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 6789167505832317108232) (lf 909407) (lf 909407))) (node (node (lf 87971467526284) (lf 864791194952532022) (lf 1098989367538188362) (lf 87971467526284)) (node (lf 96718788228421268288241696) (lf 9298077833243826683932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1062954525352886292) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 8560036924712169029644) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3539291) (lf 1044949472692207636) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 138551552344160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 837769594302578742) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 129749620613180) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 878287698908119056) (lf 8560172049193664806954) (lf 18143082815497)) (node (lf 33538930286613) (lf 1080943082923016208) (lf 33538930286613) (lf 33538930286613)) (node (lf 1613973) (lf 113256140816462) (lf 1613973) (lf 1613973)) (node (lf 13872528070710259417144) (lf 1099000918718709842) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 107212853395484) (lf 107758314094652) (lf 5838921751)) (node (lf 12416630964) (lf 131948912230424) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 1004400582834143244) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 828737102253850632) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 981886984287633466) (lf 1564827) (lf 1564827)) (node (lf 1459221259950268482) (lf 1080949680529866780) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16846266603) (lf 1004411579695415334) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 1044912086343712780) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 882782498953134092) (lf 90119)) (node (lf 8191210140627507527822) (lf 1080971125435793466) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1679557) (lf 810743596881182766) (lf 1679557) (lf 1679557)) (node (lf 16846250187) (lf 105014501277734) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885804043) (lf 3342685) (lf 9003056024455457079316) (lf 2885804043)) (node (lf 15839084684) (lf 138549404860536) (lf 15839084684) (lf 15839084684)) (node (lf 114912724082885) (lf 918834387595395126) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177937) (lf 891820484734795844) (lf 16175177937) (lf 16175177937))) (node (node (lf 1224996691971784712) (lf 819744752043212816) (lf 1098992669697146922) (lf 1224996691971784712)) (node (lf 4094074901) (lf 79172891050000) (lf 4094074901) (lf 4094074901)) (node (lf 47834326425623) (lf 1135039055815114838) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 129757338239068) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 1080953531236483100) (lf 114362765885500) (lf 18143619751945)) (node (lf 33539064487963) (lf 1135026961187029016) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 8707691939896383438856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3244349) (lf 6567788569145960087572) (lf 1597579)) (node (lf 1368227) (lf 105564055994432) (lf 1368227) (lf 1368227)) (node (lf 1630405) (lf 9298077843139431333934) (lf 1630405) (lf 1630405)) (node (lf 139104396091627) (lf 1098983323848310826) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3260781) (lf 936849888703348774) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 6641530507245635469328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1135009369001033786) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 107212048367632) (lf 8560172053591711318066) (lf 1543675923)) (node (lf 65424633258007) (lf 95663954444312) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407790235) (lf 860264503768612872) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 7453115184498247565320) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 8707755023276515573828) (lf 12550627475)) (node (lf 35738222026805) (lf 8043591149838238384156) (lf 35738222026805) (lf 35738222026805)) (node (lf 893029) (lf 1099000914021089292) (lf 893029) (lf 893029)) (node (lf 3260675) (lf 8707745983091911983112) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 7231952420594004721684) (lf 13221568645)) (node (lf 819750800901554310) (lf 113262784675918) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476048404616) (lf 864790090944610356) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584211047) (lf 1099000916571226162) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758505101) (lf 3375481) (lf 882796792604295206) (lf 13758505101)) (node (lf 11289668611578937106450) (lf 810727103535677456) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781650092016033906830) (lf 105559559422016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 1099000917913403462) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161436819) (lf 10939449368) (lf 936856486981173304) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1135007169977434136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861196) (lf 1004410478170505224) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606975724) (lf 6272640657369000624136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85835946946058649289785356) (lf 981883685752750132) (lf 8707908145663846449220) (lf 85835946946058649289785356)) (node (lf 532543) (lf 8043645193033766928412) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 909832138022010900) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178773) (lf 6789068428839538032652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 936856484565254164) (lf 13355835527)) (node (lf 1400875) (lf 1080983768276009050) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1135006070466068532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 122608700391484) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3473791) (lf 9003074048749571244070) (lf 9731956875)) (node (lf 1482805) (lf 864770299064221712) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 112158239801420) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 127557308317791) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 878300893853155356) (lf 9002956965054864048184) (lf 10537312389)) (node (lf 3825639449) (lf 927853678659469336) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 1062954524547579912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 765686709618032648) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 107214598307894) (lf 129756331606108) (lf 221207)) (node (lf 1153027620231119008) (lf 981870486714236956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145191) (lf 860280998456541222) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 7231952416195958210572) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 9518817189505810874372) (lf 3277107) (lf 936859782563315724) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 918839888039215168) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 819750797746552878) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1062972118746890278) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3440993) (lf 936842192121839654) (lf 9597722763)) (node (lf 61026049810447) (lf 810727101253746704) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 7600923351756606799930) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107210014928) (lf 114362363404356) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059469) (lf 918823943845543952) (lf 8560118010396182773810) (lf 114908697059469)) (node (lf 101716973740181) (lf 864776894657298456) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 9298239996915272777818) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1062977062656868447) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 115462680231996) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 131949449314328) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 122609506287628) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 909801896486076424) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3350935) (lf 936839991890591764) (lf 1089541)) (node (lf 827445) (lf 927853686511222860) (lf 827445) (lf 827445)) (node (lf 1908935) (lf 95665565466670) (lf 1908935) (lf 1908935)) (node (lf 16980484331) (lf 105015306321970) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9002839861568947552294) (lf 9887797105876965343236)) (node (lf 16174669969) (lf 702640712478588944) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339913230) (lf 7600977398250670227520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 95668450738200) (lf 1062963873214988338) (lf 5570224147)) (node (lf 101717107957927) (lf 864790088797028376) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 666607518017028104) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 8707493781512778776584) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 8707773037675025088580) (lf 14698373275)) (node (lf 68723570860085) (lf 9297969746852769595420) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906709733) (lf 1004396185324437524) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 8707773004689676255240) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3162443) (lf 8560117993903508357140) (lf 1105927)) (node (lf 8486322024707295297670) (lf 119857706909782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 7600977391653600460852) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960495) (lf 1004410481391730744) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758603405) (lf 3506553) (lf 909818390368567334) (lf 13758603405)) (node (lf 102816619602099) (lf 9297969740255699828752) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 981890279936835648) (lf 16174948559) (lf 16174948559)) (node (lf 16980549861) (lf 122609103241290) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496389) (lf 10939531288) (lf 9002893914660080746552) (lf 15944596496389)) (node (lf 3825655861) (lf 102261024309272) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441746460) (lf 909801897895477256) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 140754468897004) (lf 7453232278088559411208) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 86322065875085) (lf 1080962877555081268) (lf 1098987168514932806) (lf 86322065875085)) (node (lf 1581247) (lf 9298023790048298139676) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1004418175557320724) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 6567788564747913576460) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 8707745989688981749780) (lf 7305658333200028598407)) (node (lf 1342130966160039946) (lf 1135026963804553306) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1679437) (lf 9298140896832749518900) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 122609640030268) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 89620667195420) (lf 9002839863767970807850) (lf 13892706443)) (node (lf 4094074931) (lf 9298023783451228373008) (lf 4094074931) (lf 4094074931)) (node (lf 1728709) (lf 981896877006602316) (lf 1728709) (lf 1728709)) (node (lf 70926621122665) (lf 134154378182751) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 878304192388087836) (lf 8707908139066776682552) (lf 1237015)) (node (lf 8120705081) (lf 1080976068271767576) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 1099000913752653832) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 801715504489578504) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 878307492936286266) (lf 1099008065410072684) (lf 1319067)) (node (lf 614467) (lf 981870487116922908) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 1004400584578973734) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 828739303424589836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 114358605283340) (lf 1335429)) (node (lf 6509830169) (lf 105564055715904) (lf 6509830169) (lf 6509830169)) (node (lf 12027664488512300269574) (lf 7527136368864564609070) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722662989) (lf 882810541734133802) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476787339) (lf 3539297) (lf 9002776811174164250662) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 918813493921251344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 9298023806540972556346) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986896979) (lf 1004418178778546244) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 107212048089104) (lf 114361155158066) (lf 10805715085)) (node (lf 101167217918100) (lf 85768349646872) (lf 101167217918100) (lf 101167217918100)) (node (lf 67626206978123) (lf 138546787582048) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1099005867393450088) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 837765199141748782) (lf 134154378182716) (lf 1269787)) (node (lf 138001260109995) (lf 7527055294175667142684) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 76972190040076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 1044909887320457224) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 7231889370199221420052) (lf 1409392645)) (node (lf 3154436103) (lf 112161125564492) (lf 3154436103) (lf 3154436103)) (node (lf 14027366537) (lf 9297978767246163886132) (lf 14027366537) (lf 14027366537)) (node (lf 139104396091597) (lf 1004411580500721714) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321394720907) (lf 3482023) (lf 114360349851686) (lf 86321394720907)) (node (lf 16174817425) (lf 702640714760290320) (lf 16174817425) (lf 16174817425)) (node (lf 114912858267791) (lf 8855355995265201438784) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 107214866432024) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 135802102669479) (lf 98962489376792) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1004400582565707784) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 6789068426640514777096) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069845) (lf 1135002774548742190) (lf 1062963874422947908) (lf 51129237069845)) (node (lf 68723839311901) (lf 7527109337371195686940) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 1004403881905946644) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 1098992667415445512) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 891794094777925652) (lf 4764852231)) (node (lf 3825524745) (lf 131952334995542) (lf 3825524745) (lf 3825524745)) (node (lf 120410416455883) (lf 8855355988668131672116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 945860937456959544) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3391869) (lf 1062963872409681958) (lf 1140973575)) (node (lf 133603213615283) (lf 819734305072136208) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 1135012667535917120) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513980596) (lf 1062960569982378058) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182836931263069331474) (lf 131954482479128) (lf 8560199078488010473528) (lf 10182836931263069331474)) (node (lf 35737953558553) (lf 918839882200645656) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 122609506254856) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 8707610875103090622472) (lf 1007735) (lf 1007735))) (node (node (lf 87971467575444) (lf 1135006073083625524) (lf 1098992671844630602) (lf 87971467575444)) (node (lf 1581121) (lf 918820092333621276) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 7453232280287582666764) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1140924421) (lf 3440987) (lf 8560199058696801173524) (lf 1140924421)) (node (lf 12550758539) (lf 10939727968) (lf 12550758539) (lf 12550758539)) (node (lf 59929625469003) (lf 1080962874669400116) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 127550328660028) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 1062942977796046890) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 9298077826646756917264) (lf 7852171315) (lf 7852171315)) (node (lf 14161584277) (lf 1135019264605683788) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 1044950569250971730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 909834881834975292) (lf 5838675991)) (node (lf 105565532897460) (lf 1080977167783411736) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 860278797688422412) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 801715506637062152) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 927848738104918074) (lf 9003074085033454960744) (lf 1826977)) (node (lf 1663171) (lf 1080949679992864796) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 882810541465698342) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 882782497342455820) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1044912086343974924) (lf 1335431)) (node (lf 10805813393) (lf 105564055797824) (lf 10805813393) (lf 10805813393)) (node (lf 13893165191) (lf 864786794020339758) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144652) (lf 105014769713194) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 3539303) (lf 936846590168416294) (lf 13624500363)) (node (lf 11745419407) (lf 79171279847440) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 9298077849736501100602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7718199347) (lf 1044942878508122180) (lf 7718199347) (lf 7718199347))) (node (node (lf 14026940553) (lf 107212048171024) (lf 1098976173398392882) (lf 14026940553)) (node (lf 134152566751380) (lf 810743593928343576) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357895706) (lf 122608834625599) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 6124949611188743929864) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 918829992434565166) (lf 129749620588604) (lf 10537361555)) (node (lf 1126004372998078634) (lf 6715425576528734748700) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 936856483759947784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 936846588960456724) (lf 4630683653)) (node (lf 100617059360903) (lf 112163273244748) (lf 100617059360903) (lf 100617059360903)) (node (lf 1908945) (lf 8855274923874838855732) (lf 1908945) (lf 1908945)) (node (lf 15906676941) (lf 105015306584114) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321394720901) (lf 3277173) (lf 1062940778772791334) (lf 86321394720901)) (node (lf 32439150206995) (lf 783705506442493968) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092566125297862) (lf 8855365002464456196160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676557187077582389300) (lf 1044943972181205062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 112161125400600) (lf 1044936275599523896) (lf 12013723795)) (node (lf 135801968320663) (lf 864791188308672536) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057741) (lf 105012487749640) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 666607517815701512) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 864790095440904244) (lf 8707809066472044118084) (lf 33537050976269)) (node (lf 11658900736126696767516) (lf 9297996768450533867548) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7986815079) (lf 882810540257738772) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 1062924286098636808) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 81370034962452) (lf 10134560903)) (node (lf 860217) (lf 138549404860502) (lf 860217) (lf 860217)) (node (lf 120410282221707) (lf 927840487338524724) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 1098983324787834936) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3359103) (lf 1062940778773053478) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 837748703581650960) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 8043708269816829296716) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 122609641062482) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 138551552344088) (lf 114361558073400) (lf 99516339626131)) (node (lf 66524279136281) (lf 105559559241752) (lf 66524279136281) (lf 66524279136281)) (node (lf 70925010313249) (lf 74773166784520) (lf 70925010313249) (lf 70925010313249)) (node (lf 909375) (lf 765686707470549000) (lf 909375) (lf 909375))) (node (node (lf 270363) (lf 918834390481076278) (lf 8707908148962381332554) (lf 270363)) (node (lf 11806492703664705601568) (lf 927827290917290012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 1062930883168428052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 9002758782482003574796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79174032212100) (lf 3178845) (lf 1062963871201722388) (lf 79174032212100)) (node (lf 1400973) (lf 131952335061104) (lf 1400973) (lf 1400973)) (node (lf 51132458639373) (lf 7527136373262611120182) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194321) (lf 129757338239036) (lf 16175194321) (lf 16175194321))) (node (node (lf 10035172900632860393480) (lf 783715955024183312) (lf 936859784576581674) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 1134986279256768528) (lf 64325524332597) (lf 64325524332597)) (node (lf 2007189) (lf 981897974907617358) (lf 2007189) (lf 2007189)) (node (lf 13872528070710125199416) (lf 127556167467100) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 1044942872669356092) (lf 12282159251)) (node (lf 12886417590) (lf 8053768216) (lf 12886417590) (lf 12886417590)) (node (lf 1990885) (lf 1004403881369075724) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7231952413996934955016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 981891933633462330) (lf 1826971) (lf 1826971)) (node (lf 1459208065340948484) (lf 9298239962830412316700) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906726091) (lf 1004413778718703654) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 1098955282677465100) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p34743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c0e953338d864cc6201884511814cbe3e688c0a65b06b491f442380da176421140f181e203b4016440387d6100a995c58900424aaa994c5530f2a1592993c7130e914c9610783a9264706640e540e7835a039c10347dd907a1f72990c21d2619195e38a839e8ad3154c2b446558cae19542cb531f911e232646588c8967f0dcc1ae836f167d4c761b9836f12794c6606181da9e3b4c6498e81c3038a3c7298ecf3f037e3caa98dc5cf0bd54c6679c8f2303823e5298bc061262b011403f530587d600fc0ac92df0805320e6419304a6174c2c4c553138f2e18e43a3531192b601e4493530f94520db44ad530d8aa61e542b2928d07bd4c2e51483a914154c261fb860b0b2d4c1e8188fdb037e42ea1d0c3d107411ffe41787fe99070db41ad8c82a60b2d141aa8b62a6070064010807ea603007403f52ff80c2093297ec5d70ba61dfa97dc71507414be665c8bdb07523272940c79725010f9e3cc83e6a5ef089c2e78248a5eb03641e5864b0f224a64919c675100348cc40052f381b20a5a978c21f20410e8e1e883a2a5df0f4438a83a2a043068c0ec50118f061aec39d46618cc219742cb500b810609c2800d0012016401c2399020a01740048088471201540562cf8402a02311dc800d015202211f48004c35a45a1ec21a8c35125de4bc4619837118694bc61ab835f18954bbe1a88b3b165a0d645974ced99da33e429a8cf2a5db1e1439d522b87de17dc91592e6a38711e423a91c2a5d700ec20252e987a21a8c353839ea5cf023413844058b4a10123d0c4810b4a17c41f5808300761e82422c88910894b96095803d061a493492381588f9b22243e652e38d1219f43bf52e186e61b0a96fc8470f9f20bc3e752dd8b0a161c39052198bb2486296dc7730ede1db4120834904020a9a96cc7990e954b5e32583cd01b20a5296ac8d711b222c2969c78907b94b462a987910acd1d3e06780c301761d3c032802ca59f168c0199260a4db168c93652cd8b4e17c4041926704de4b2e91687e8a5930fd42ae8422a58f0a9c04c80f508d14b16046826e9017234c40551cb8b56169c8e552c3a58646dc2d491eea587168c2d291b8a583051c276432b87960caa944c3c72511100601a8400a57f0fd403380f50845092e113806d0542092a95ec09508cd4aee0d281a108cd4ae641892b791c22002102c1f5040a048a95ac5530ace0724959c88d256323643ec52af8cea48cc42b52ad8e221c3c2cb52ab844e092a94ec09508d148661139218a037406c8db929d2351406e955847508e6406a955d1d50902403a954c60708d2119401287170b2d3eae7cf8fb508e63eaa953c3cf07cd4a962d885eaa54707a408252a18e261d2a55ec2b105522af294fc19b0a3d4a7623d847320054a6e3258674a533192c11a82968987157407a84c2a52f025423552959f3e3ed42408f28a5274a4c8db847f20354a4e23e848320054a4680b91e7090246ca947c553043a4a242b3928d9072224e44a8892a5170f2c1aa9289843a0f82943c70d033a0e42942c25321894a0e1e8871d250319543bf527f8ab60f4438f877e83bb1ac40a382e083b7076c0f781dca4d715e49358622a4fb0be4094815aa4f7026c2c585890b0a09f40d3802ca4f320fc20152778f2e1d1293ac8a50fd549ce43588e10fa149c639784830c4549be424883e87fb0fac1fe526d8e62188a935c8a311a62262934c72f0d89499e01c8230a4cb17bc30f52638366056a930c3090461497e1f58404a4bb17c430f525b8802496631192579082229646288a4a4ab0c243fbc7310d891e8613887f70f4220fc202484f909e234c41f5253838202ca928c6af0e3e0b8a927c12b02b549362d5830d0461492e10881ed0aca1f7c470888aa493056c923c7ed0f9722b43e552458382120c05a524382ee1b740c986fd24831f5444a88ce902b0f2c0ba86df065a1bf440a88e1118d48fe389852ca4770fdc91d46258b9e0cd4034824c8c4318942b68620a47b17bc23b8622a477182c04f8468a4731c741cf41398b2e1994351877e826f04e409b82068987198c26151fd8aba198c263474f839e074405d8207026e47f23a6c74d0ec61d3a8fec22701a200b40e781d123f9484e1158313242548de2ae84c2a44f489c3fb52358ec219d446f923391c222ba918c8d3109d21263d088489097000c179884aa45b234c3fb48678be248b23d4c7a910cd48be2e0841890970e1434a82cc901f1ea440747a38f46212a916c8a30c4548ae22987ad8f5a1ff2914c84f244f234c45148538f0a19d23d6c7ad10a51fce46987f2a44b20343fcc8c50ff1488e084922191221f0645b87c0a43f06040bf802ca43b1c4c0d2852ca4370364083521980da09321efc3c707bd485e04b829b04f90d4e187813b05c10d4690b835106d60d4c59f4351a42e320c1a88b62a42f0d941a68363168948567da8f9f08fa3ec2909c13b0d4e0b82908c1f1241f07e40ec520da41a452423a9154a41b11e423f9144a41706840d2846aa4131da43b383f507ee131a902c1f303f60762901c30922d9480690192052401443688682fb05d2445a903cfe305ee3ffa902c30305d2447a901c2fb24054806900920386120bbc8885201a2160bdc8a151ff86c60d944ad510da21a0bbc89d51fd80d2081a1ffc3eb07fd47ee019803d00723c728fcc21d07b9) (ReplayFast.packedGroup 6 0x4f8e2649390a7c315a49a181928197032c0b381d4a7871e4c9e153df8fa61efa9eec7f1108d4f6e95b87baa7b31c34225851ea7af0f749ead36903254f4e90f8346895f039425753b9841e4ee29e8c71f0a614f3e31a85968183030405c802ca79b1c1c0cc83c90a861e1c10885531116223440e92b1115a0e4c1c881cb039a1cf439d9261010617c434a81290152187c451922d101615e413782cb0dc219443f353818c924e029e5c0d9278d4f2602480d0a78f0f7c9c38104a78b192c9e1d38d117619ca9e0c73d277f1f7446e53bd833a1c341c953bb8d921d129dcc54326194ede0ce851ea76b101c24f53b38ca6317a9d8c06125554a8e95181cca75f173c95553ad82ee064a9d5c78907bd4ea60d2852ea74f08442b453a58c9212b29d1c1fb02454e860cd853d273f1c1428f539d84c23ed29cdc0db0c92041c1308674a733115c297539787be4e5641c9393912615a29c8c45709854e3e22b8677835e1c7c29746718cee1d54338538d841e4e2e3c983dea713101c25253878f8620e29c2c79507bd4e0e4498806a703036c256537f81b64df69b68106a6f71f04083537989f612929bbc8b50ce94dd632080c709494dce0e69371a56615929b7c7130a5d22ee41d88baa6db1f044488568a6d74d842b453698faa20e29b3c0d3020d4d963248674a6c715949b0c89311714d7e3298296a6bb041c3e2c7c50ce94d6e3d48842a6b3056c00580b2a6af159439e9355915a22329a9d34d26a34884083533787ba20e444985648fff1ffc3f2531d834a31b2987c7af11154bce02e805f040d4bae3d587e2a5a716bc2f55223a4464d32963c1ed11354b1608286730f8b1f1445d52b58cb21312954c01b00fd4a7e1548c0aa52716bc98d52918cb21a3a947c70511a54a2e06d8106a5031e1c93ec5430ac949e645a8672a4e3208c44b5269828e1ac417152618e76168c39e474f80921d3a92dc5a924f1492e2a9924aa4ab0fac92d524d84224ad2922c3f7258d48be01b9244a457168c934521b8b5649528fcc5a324e1470e1e3928e902b0d7c40a5015a5264a42641c3d1266d039e2ad80e6967f11ec8e148eb89024baa474c0352029239e388928091cb023491548e3a63a4c3a470c3cd25e5237e59f8c8291b30f1c969440587d61012200c3eb0801235e2fb92c491a7155494f48cb87da48ba462c03d249922fe2d59260916f1e54945489587ee4aa2444c03f24f90f861e383e0852b0f3414a487b8432486a20ac3ed0829106e1f6841a865b0f2c1964297879a0a5a148c3cd0521114e1f7845286530f2c1944293879a0a4a41ec3c723f10f761e383dc87b70f1c1ed43d9878e0f62272c3f109c9105e1f6841688330fb420c44e187e21382271c3f109c5147e2aa851e895b156425647df907a1f7a41dc83d1075208e41e8822903720f440d4809907a20223ebc83d0fad1f1641e87c483db22540f647db912a1f6a42ec89510b920be44a887a8f8722543e147d5912a1f52007c82f001d20b6417882c8fe320bc3f847b9905e1ee2409c82f10251eae44487aa910b222444247b791121eda45ac8b71169216e45b885a900b22dc402486d919621b2456c8d911ad21d646c887490ab236442a481f91b2207a3f3c8e10fcd1ebe47087ae90e72384439486b91c221aa42bc8e110ad2076470881c914322b445f4883915a220a414c8ad10512206462888090a323144284827918a209a3dac8c50f6915e646985788f3f234c3cf486191a621823b0c8e70ec1227e4758760913b238c3b0489b91d21d8244cc8e50ec11f9e46f87608bf322842fc45c7913e171a2bcc8990af11f9644e85788fc7226c2bc41ed8fca07b23f0c7e303d91f7e3f381ec8fb31f840f647af8fbe07b2007c7af001d1eae3d5800e8f4f1e9c00747a58f4a003a3cfc79f001d159e10885530ace223446c87d90332072c46b87070e76222c470881d05f20e429a7c5a324c10e461e4839087270f241c945218aaa148228ec5550a3914262ab85088a17155c285450d8aae1432257c559095d11461f7845088ab0fbc22a444f87de113a273c3f109cd15962a985648ac3154c2b045638aa6158a996c55b26594ca610e93288caf0f4432b523f8ab648fa1f3c3cf07cd4bfe11392fea61308a498452fb87a24bea978c0c525e14d3610d92d0a5131e5494452e78bee4b9a95dc3f725754af61fb92bca5831ac4960529787ee4a5a9a5c5a724cd49461159250a50f0f24943529d87ee4a7291cc3d124710a9e1ea82a6898f157426345298ab614a2236c3f708d9119e1fb846688cb0fdc232435384560d4a260c55d098112fe2ae84be898b1574262434387a60d0a1a3c3d3068d0d261e98348874b0f441d2439f87a20e7a1cec3d107390936113824c8493089c124424f844e093a90bc229242d0b7611582dc85c308ac17044ed87f213b2123c227048d0d061e98340868b0f4c1a242e584560b9216fc22b05bd0b8e11582e284fb08a413e446987ee11a2235c3f708d514c62ad85308a5b156c296452b8ab614aa297c55b0a5d482e1fb920a88470fd421141dd84560772312c2270c494d26022930102d94d1e2d886d6a68b063c9a1c88f0fa7232c3e9424b8bb2092a9a0c03f08054cfe0ad933da5be100a99dc5b10bd64ce62c386d68feb232c3fa486f912a21ba40bc8cb102d4cde139839ca66b)) (q (ReplayFast.packedGroup 6 0x50b2566cbad05b22b3463982110f4e031c32082b118965124a1681c5038612943a685011f952b3663d8bad05b21e9c639854323220edca2049d590da223a4e9c41f098921ee7d982551ea1108613088b50ce10b6656682d926f2312c10c887b0146033c62c8c730f2a108463b82ad284e302c230c56524425012210cc4118f621ec1428acd05b24de462580c9014602ec3d38c730e9a033c62c827f13aa274c2108c0b08c214cc9d98c6d0ece1da490e84eb09ea00b407882a700c22cec03c921488c31e5410c91c304ba488a210cc4118f621ec1428acd05b24de462582190192028c05d8c730e9a1e540678c5913aa274c06c864b280a4fb43dd87c10f86317c95b88911172157414b85650cea08cc29993b30bba31b43b287630ece1b2436781a5243a14bc230859709d6176c210802c988321ec0518acd26f2312c10c8789188231dc1568c0b280a1f0441b940d07c131069bc8c4b0f120b6443d80cf18b20a1413f80bb01462b3410c87a70c3250fc8ca8c0b075631040d183a30e3e1c74636846b098650448ea487b8f4e0b6443d942b18b24de46258c730f2a076ca0787a718e6312c98e853303ee31b459d8381243a0db427b8feb08fe451aa16c795281d50ae32081db0e9a140425253fd90ea223243dcc7b18e64ff463b82ad18164de46258acd167601e41b6887b270e4a229fec66727fa31caa04c13525d54ff69bc8c4b0f122b3410c82d9285a4e5c1d58c41034609cc1d1871f18da14d4a07537985b22b3415982a918ee302c9bc80a3019e0a1462c93fd18f61e6463993b304361e44a1553fd959a1e14a1f821b18e54de61548c0b056631dc16c8221159a4de463d879918e6086c3c89401269a4c74a188c58a6f30acc15482d9285a31ca94fc21300f2041a16ccacd175a0834a048c4b288a31ec9bc80a3050a0b6463b8797055a302ca0287c1112231cc3ca93fd0ac90b6616c929ea7230f7c0e687db10710b66a04944526f209fca25828518f6312c5d680cd017a31cc3c980a313aa274c3a693910752310438a92ef0cae4ba43a581fb034e0b843b382d9054d4e46566820d0f4e4f1c98680db0a6e4e4462f544f81b604129bcd379253f316494f8c72a823112c62f529f959a2eb40549409189608343ca929f0a82504463b5379a88a31ec32087a726f151363cb874aa897199c15c5379a6f21d32a24c7a71ff24c340e0874d094a140482d5445a812312c5668bad041a4eac41c889328894e469c88c6ca8132eb415982a918ee302ca248c7b0f3231cc566820d0f224a7ca008c5928124d32a24cacd0552302c1598c77175a08343c29401288b4a046395443a7ba100a962c64901b64b12a1fc6192829320e435888b0ad11e9e64182b5287d0b6611f82d9005905ce13992ee82e305cc0b882cb101e1e9a9fac19927e950fe6398c83287e0874a20c2b1189550fea1f8c5918ee31cc3c88c832882312ca228bad043e046c98e85652386222c44892b7116a510c6415447833e06840165445a882312c3c88c830a8215948e1888b11224adc45a94438556302c325929b04b20a5c26880e518bd51061588c82a63b14cc98e53f587624fd2a1fc4d7190550f60d281d8a877081c19d82a68fc31f043f053eda58a041430c87bb27da31eaa1cc87510b150de4578672a7bf4f7c08353fb83464bba9d9c53f0a664fec63d4c8399062b34639821b05660ab46258c0b0f2a0364a1b8c59284e15948e1888b11224adc3e0810704ae238426793b2a86f13546415435833e05840eb53438ad24d0c0ca4c8398e631dc3c88acd0436320c1548c4b281a50ce9ca83e09907320c15c53f98eca1db43a553278f7222aa641cc0b190631ec6398c770f222b3410d93f904421e64a00934d2862316426c85330aba31b40d2921d264e13e40eb5431819e190481081d90e960684388942f84fa0a1a641cc7318ee1e445668c8318b214fc30c934d112222d4339864b18160aa4a078c4a990731dc3c88acd04364fe4067942d0552312c0ed9397075631040d18c8304e604ec1d18b3b24a20db46368535238550b663b8acd18160ae43c8821b04425064a15d401269950a63c483ab278d509e29f853318f631b4a12c7970c724a82a11c44b2843194c25646ab8d561dfa14ac6530529507e1109020a83b182413e541b8e3a0e8aa0cc535263b4c740ec54178e2a4b62a0ac0d90c964b12a09c199075207329d5c3b727554fe65668bad27f23164054820d18e6150494f8c770566312c3ca94118aca22441569410a53f1504054820d0f224d3491188910f8204140f4924d253e312c8e1818916754a7e10680a90a824d3444887c1020a036494f54119816501e3e09404a79b0ec49e6540581b204129fccbad09aa2b34639940518f631dc3c8940718960ae49fc83a9188209cc97781af18da14dca07d1c3281b0db459d540b8eea0a9aa03cc77159a501463d8799280e502632093fca80f1e44106856528024a7aa02c20d0f0e4a0426a8c7727fe500494f8c4aa8071e1c2b25401912222d43e0888b256e0364325929b11c2096c08353ff876e4ee29fec53727f71d2c3898c6ca7f32b3463b8c730f2a08349ca938aa7ef06649fac70707254fce3c493f187be1cf49f7c8ad10654fb642b84ad0892112c63693a98e264ea29f5c71327d306949cc53e7a6d619ca9f2c60f0945) (q (ReplayFast.packedGroup 6 0x1e1491988e0aa4f17c42f78e2329ea3b42a69c38529a5549624a8d52aa471dec3b583d5079e081434782b8aa430f4c1e7837eaa3f1cd46f54e5f87a6397c9098e2aaa0307747039500aa3b17dc3ff92e6aa3748b41385501a9ca5404a8bc5a10b5a3a7aa80d4e503ba53f4a8094bf2a2d546640b87d8aa2f51cc75e8e9f1ac6014c02083d307aa091c12494ff003616142dd8e4107a20f5413e8e23046239e43f48385245a212497384191da2129c23455158386056aa89c5850c8554060ee94fd2a0254460208e10aa035394a8081dcaa1f04ec172550d82ee51eca85d241031d542695a880111c1541e2ff929caa0b163436b55038f3e1ec405554fd85ce53f417794bf1a7f39e41308d3ea9fb53f47208261297e34d2a80d4bf04c2350a6b3c2611acd53fe1e883d307aa091c00e82e50b0e0922a7ec3d107a60f5416f82dd0b0e007412754c587a20f4c75594c51c65024e049827ca9f7020c05754f9a97e350a6b3d4bf1acd537e02094dea9ef1fbc422925ea9eb0f441ea94f38c16027c13e54f18be215e2a77ce0703b953b62fb8452a9d72dc4a73d4e7190d53a61bd8e2aa727520c9c98818a9cf0d5c1af8cb8a9cb10cca72484d8f522132a72c3d3079e237c1bf8e52a3871e5429991c2a9c7156407281eca9c32a441ac8a94a8e70f4c1ea85d900da093a703c3d307aa4bda6fbc5ff252d37ae2d3823124ea48f26d4c08528e602ca0eecdeb1b52077427e8df69aef006c06841dd9c0e077423e847f1aed077602085ad03ba0b9ca6fd25f2992211a708d443046138362e084149c0702342fb84549beb02140594deb9c0e380c70888c51bd600f40ee82e71bea1fba701c03d03ba0b9c27d8df70b5a380a6fac7cd1be9380e11887ef0f9a37ac6facdf502b535de6bb82851c1937d60e18df49bd704ac0948e031bd653761e883d329b7051c35882e4a9b317fc32154d7914a1872a6ad48b015d534e000800304e2489416654d19012227a970c69502525344165881110161f3445e92e102b153461ad835d299f056499786c2a98b1a9c16f4c438752310aa61c083016553062f8900aa9171ed43f54df187a60f3c1bd4ba197462e841d58bae9bcf1704029841a986f0104a454b35966a14d459e41dd87a20f4c1e78df1186e37ac16f81dd288a53043538e031b5230cc70892e506da530a61bd4c51be237d41e983cf18660f4461887730ed60e141d58de7186e5336140874aa9971a5436154c98fe208c26f8c3d3079e0ddc6f854c787aa0f3c08f868b057137c6a6283cf1be20d541ad8b2ea98b53046f582ef1be9530e1bc8df0a9830f441e982df288a1a9c6d4830d1c2152fe1e983d5297b018412352b58c9619ca269c4d3256952ee1da88d8a9730f2438387e6a96f1e4c9e3c219278d52d641d889e8d571abc35554b38e0e1cf2a58d04b061a4592a10c0e5284152be449882f0aca077c28f54538436036ca298568a95b0314a55c21f03b152a60bb878d294f085ca52c18f0fa6223c2b454a3835e1c7c29653558f0e4d529c3d38707c152860cc949f8e0e0e42a4ec6410e95526e3738348a9331e1c29a8564a92f14cc22591d0a89f086ca275495880e140aa49c21b0ad15246371817d0659523e2a181cca78305dc36e850a913b15149e0481f903e2272a46c2bb0d6a0c7aa45c5ad08054f061d893c0a913223c44888c9116a1bf43ad866ca90f487c01682d106895216108819b0a6e4dcaa41c35f02ea1b7c19653658bca4d92a40c535163951fe3829356a8fb085c0c9547b8dba1be28edd001167e46ac24091da828305140a0820697eb14fc2a0853317e951e6a3c853f0a862c42a3ccb730a822c72a3bc16903a551d63c693e1842e4f82a39c53d08a951c610a83b50f120d8c1ee546f87a2068c10349d381e619644e9546d83460e8aa35c66301ea1312a34c2e7288a48029c2c21d2709519e38693b6a87f08343c280a9287d50de3f39436a54708343e187db254551969108104a8c7068c0b952c58f22086c96254618fc204129bec21b26f94f7e9ef8194a8bf154c0bb930f0ad1079e0f381a905b951762da86d6a8ab08041a441e783ba515416f418b83ce062aa2dc1510416072a940c21125015166382873ca81f503c0e55457a8ae2fe42a28cf4a8af150c29f8bdaa8ab1abc29652518eda49441a25453895a216e42d8890a8a3033c810544b84660aec1a45449819e074aa20c17d2881511609d82dca6ab15949aa873aa883155c1e486e3057a0cac40dc81b113d30ae06d80d9185550b62768502a6af1e1c9ab542b87f20fdc2955427803a05b2a0cd40d0325217e3ef885ea82306a4103540f8fb62082401c81f10054f060cc870727820732a06c7d30fb149e6448875924f1159e2a18566a7db07ec29747b38f461eca9eac0af27671ee442353998f561ff29bac1db240a07649ba8122a6f314d49945375808a01eca23531da7aa0f82979c71d04f20e8a90ac04525e600b263dc04518ef4bcc03f4c73a6aa1592636c0e504ce0a5262fcf9504a642ea62cc7d3189720d41f04c418e264e62605c40709392cee20f84c0959b094c85f47a7a56e0a4a16cc2d9159a087c3d380c30562312c59d8c73285a4c7498c8c590c824dd45d6c5010e992cee63d8c7305b20ac46258acd0186087ca0c942c959b2eb416c82b118962b3462c8c730a82) (ReplayFast.packedGroup 6 0xedc1d88b489c3f1e2438293f09c2f17bc6ebc5a51bad378e34e87070599377626784c49b8f2c54a408b169b7f07bc9d14dbb85324aaa3b5c08508f21daa6d8c57709cd36b692784e710c21f1a6d1c7750d1d365627280090835213642684e09b0b1c4c2944d81860e06fc92482309af717fc2344d718c1611aa69ac08508f602ba413c0850bde209a601c5c100a610625d1c32f04992e7e38a8746904f11ec2294773865e0b82368c48124bd18063b687650da21d1a1e2c2310782209c3f5437b807200cc792432584ee06ac1ce42c7826a0bbc166823b9d2608c211cc03d070a04a413887fb245a203c3f482cd0ade08c20fad35b24bd022604482c7008216b411d81f51af635c46c082f5025208c43f787cd078a056a0facb9f03ea0bbc17a8dba83eb2e7c2d6804103ea36ec11881290fd21fbc43087cd108a056c92f84f11cda377473841f5973e16b402081dd07a60f3c11887e90fde21843e6884524be08e40fa83250c0204a40ad837b1c2d18060ee83d107aa18046d683851b2908e602085ad04621fbc422925f0f9a1fa491687f1173e08e43008dad070a4b9c6e3877303fa13c42968d351b0908e6369880b07d60f541e7812902b6070c2788ef30d3e0b34165838507620ea470f823918412e7e2d680411b6238bc18382310fde1f346018e3a83eb07d40fe8b9e847716b402081f503fa0c7c6df8da3047638bc11887ef0f9a2e8c5cfc1d7173d2e8e7178db11746300e0e18e3e974736c40fa81fd079e057460181d71745300e1e983cf06ae53a211dc5ad00820fac0ee83d107aa300c6f18e81025208c43f487ef0fe21f340ad81b3173e36540d98b9f070a08ec7134c0383ba0f441e983d51cae36ec3008c031b59395e34a85ad008207741e983cf0252395c11887e910160b2c192837b1c91395e09486950b5a010472b82309b4736fc2d680411af635c46c08da3025208c434a8e578fd21fbc3f6880b0f9a228416688891c9b0ec43624e3b82b604ac2788e3a9c8b16b4719c0410461385e2788e571cb6377629d8e529ba330c437c4dbf9cba36c41868e449b0b374423e8ddc858f02246c28e3303ba36fc16383252a423932163c12905ea00f41428ea504fe169c7328e1704620e143f4880b058d3a4e40587e89cbf083c9c84e5d85ee0bd46f14e53826a1a7c2734e41a9c6226a3f2c4730bde188a11cc1dd07a20f5411c423b83ba0f441ea83cf058a0ea46028239847608e43f2879f0bda020413e4db580160b32300c5ad008253d43008dc71bba08c423994f6986320ec4684c03870a300c11a8c309b2b08d46014813859a204c3f24d6b842a0f826b3c8d110760f826a1c78f07c130ce23e840480ab021c02a800e973f0f441e983cf186230cc1d48b9e9a73036410c94289a4b046c06843c583863652044c2bb03ba02242d685ab1ad502261e28d431a7e0104a6e81dd1b6a34e46928ef51ace0c3412880889acf07747898d671c47094472e4d39aa4234e26fbc0150046034269cc1dd04a234e4a638e529baf497c92b861e9b6b36a4a908db4811302244624d6787a20f4c6b1c6a706220b7a1e2cd43057636fc6b38d6281131a4c09583f103ba0f143f487ef0fda21843e688a109ca139c92781590d861b1436e81770e0a14f40cd820b0f061bf492188cf00a220bc0f6879f0112147a6d4c25103b935aea628eab062235726b3c2e7061a53126b1ce65007a537474982310fde1f3492781c31d311fde34987f69a8707741e883d3288a0c3c6a18d5d84a239326a1c3d307a2511418782bb1a860f4c1e78d5d11be39226aec0411a9b510c45f4d4383ba094472f4d3983ba09441298d389a7f09540ee4d35892237da300c3d107aa18040494d2d914a34b2693c5f123f11dae288845489270704a6141dd892634fc0ee8261297e53fc69a4499a4ea187a249d5011ac6124c24c877b0ed653bc24a868f07aa0f3c75e4493892653bc0ee94bf1a4e548a696c455016614f491e4d2783ba52fc6b38d631a8634fc2d082611a4e353411882f705ea35ac2808d2c9a9b1fac45287ef0f6e1fa491895011ac6121c6a18d3f0b4211bc6ae8d4d247a17bc6d44d9b87aa0f3c15c4d67892634fc6b381dc8927358ca80849303ba52fc10283d5079e18ec15c4d639a7e09846a18d631a8634fc2d0950108de1fbc422925f29f207726b1cd3f0b4253bc0ee94fd0461350e0ee94bf006600e402095011a8654946934d3f83ba52fca7781dd2a02358c0198d3f1b36375c78684991c81375ea778d631a7e366c7118e9f1bae210445295272a0211bc1ea83cf0c3e199c75ec0c70571388ea778d3f2a0212547724d9ba9de5404a8b85a709323c3269fd4ef1b363c347118d3e9c8353f474f823127ba375a711d4ef2a02388ca8b4d3fa9de366c7868d630066077475e823129fe39041778d3e9d7b53bca8087ef108a375c74f8e2389263b926ebc0332a0211bc92f4d9ba9de366c6b180332a0211bc2d395271c463b440428dd70fd21fbc3f592310f6e229422a80b30c4614f477f4dd7a9de549c2d381dd28e63af4029803307da0f4c1ea934b049253fc2dd8e4105ee0bd47898dd709f23bd434f94089c4753bc6cd94f51c4653bc6b180330b4e5404237952724660f4c12e8e5d079e4d2c1738376a467020c3f487ef0fd648b43db88a504de02bc30f86230c96)))) (q (q (ReplayFast.packedGroup 6 0x2e0e379855b1daa127426a8b830bca34225c1c55b295217945c14ed58ab633aca548b6a8e570214051855b00e2011439586f308821274675947516d51cae35e86c30e560b9c0b681b3015a1524763c0db26f9394e1738e529d833b1c7604e898aba170c2e08dfb08463a22763c4411d213b060048ea584c2351a751c061065e0a641234e5383b205b2721c55d1c26108c7634e2582760b8a6f1c0091bb609846b04ddb88823b8a6cec55d0b861704696ce0908463aea434d3610ce517e6256885d0bf1145600484ff1baa372423c80850a2a378443484f51b86167c01d8ef3108e1ee469648699baa028c0fb81ff03aa36742da84790ab6373c28888691b661a9c6de81c517aa190436b48698c5a21a43f88d051b8f0bbc6de4d9d810a11e417380391a0a1fbc3db8d2d8166348e0e28dbc9a0b1684933462d8a22394a28ac08508f200242cd85ef0a2a373c27a8dc30076497c41f8847108248c43dc8d2c8a2b17bc1f7876b246220fc475850589f6370a249c6a702760c4c1714283838a02ca043c32f2425002600493a30a0a021c75185ad0506367401d8f031de60a0c6828f030c5a376c0438ea31b3a00ec42387b9092602cc71280850a29341627f80088a0b0a0c2828d9c99ff211c3dc80b2892718b41418d9d010e3a8c01d8492962b530c9d984048507002478184f11df23ba43f98ed50a223ba43f98ed5050610ac76047f38ab6157424592bc850700242788ef9010e3a8c27f8ddb007e3c0c31683ff107e218409584e707d6211c3f98cff0822003c34d856f0aee2c546918551011a022c712849105063c42248c841114a210c44184910a92151c105872d0951124610b8491095133fe00484f11df2021c75184ff1bb600fc781862d07fe20fc430812b09ce15dc77492310ab6157466f844f09163b523f9c55b0aba1fcca6e8ed49047232444c47f3810e3a8c00484ff1bb63c0c31684f11df204ac2ad851109c6338ca7e8f11092e3ba2316c0871d4611bc23893908a2b531476a44918f221e1c30d405b80b6171420c423d8d264cbc9274009810e3a8c004846f1d4a3b542388f0280130024751808788663ba2004c041104600240a584db07f6140a02bd31f0df9002678b88230d2633fc2d4925f1086228442387b90012124436240099b8e376c78b88230d2633fc2d4925f1086220c41f88610fe621241f58b151a461dc43b485510ab61574173836b0d763c0c28885151daa531492c8e250012153c0d9820b00ae139468281250e8a18b4a04816c80af05dc36e84df031e1f4443587af0a1a021c02b879e80132c54a548b150f1a085c69185510aba1394004812f031e1f443ea87af119e1bf436d86df08363b042118e0b051608f26e3cf1710461a4c67f85a924be210c45088470f721af4248cf030ab61574288853d0e5e3b547888e3f092217fc2368d9d010202ca411ccff1e2e16a492f8843114220fc4058847162a348c2a8855b1df20fe49608e4329de015634a87cf0b520fac17c888902521b14361820b0336378c16682cb0a7a14741d8817510ee21f440b88230fbe520c02a93f699ff3c5c2d4925f1086228442387cf107e202c1f58b151a46156c6e38ef907f24b0472186951e0613cc6ed82f9111204a4361820b036e0b2c0be85430d8905f62a8855b0aba340c67f817d2782038ca80c86d0fb1371e6e38f02a68b05dc10b8787268a15926e3cdc71e2d39ee1b992429b8f16a492f86931086228473d8dc70d8939ee2d4925f107e218434984e702562c5427088431cf6371c44188a10b52151ca5486bca9fb11cc2f788650f522144421845500021012a7cc063259153de62a8ba529eb14dc6294e7b85fe39eaa77c4f31bb553a62c684eca9bb4af42458ee8a98f028c14354c58ab61574a40c09f0c1611b2a24c6a705c514160e08f028953141c28284ab09524b1a071c0df01c61e7a58ad481162a53145c68f030ab62e1c2998b73170207dc0ff9448a90313fca4054c59e06156c58a8b8103ee07fc73d81d90e6a0a1478854819e062c5478b855b170207dc0ff8e7b03b21ccc5c38b8d0a66033c5b954738ab63972a19c53716d53bce23f925e962b2c543b887691de550a61a4837c962b1dc43b4874b1cf63c0c0fb81ff0ab6376c0eb81c3162e2c54299864116215026009846ca65f4cbc3624dc78e6639ea5c0cdc728122e042a18b86a81314dc29e8b8ca7e305a40eb53a389fe376a9c8cea51da949662ad855d257a11942338e3f1b3a17b42c2801b1e224b2476083ed0b4a3a9492c88eaa6ef039414a52eb8ab6338c29a8ce8a4931dc43b48eff8da61d2277ace5d0a053bce27f87489dcb0844768ce650ac93aae095869325d53a962ad855d257a38fc6ce84811e213a7e3ca8e99843a50ca740c7930c9208646d3cda707c139c632092d89cdb1e449a68e65a6c219d272dc0af0f6a1e92708c79307b5369e9bb88369b074fbc39d4d7d860e38ca6a6cd9d1b06167c12f8d7f1c220b9c0208d4d1aea0c541878da71afa1a54201884311421b143998d989a9b360c0208e5b062235346d34e5b9b0601041738d7d0252100c6cc884703861f3c0ad4e119c2209846954e118082360c2cf8e5b1aea0c1c7084e5d87f24b0272dc25f1afe09546bc93171caf0ac41c04e3f8ab6157471dc5ff08c91cfe3c3873e9c5f1c7c0d783a29c4f) (ReplayFast.packedGroup 6 0x20fc9188861108e1ee42f187f31c01178e23785bf1af2070437785e31bfd1bbe2888db10ed5178ea6294c31bd1170e2198e0080ab01542778dfa80ab15ac1f6859f0082100c42188a1108e1f3c41f880b0ab60fe49608def09b616fc68e855109e2382470982f90d2a01522dfc55b025604a47028e5d1bdd06de46292cb11ad05f61238299074501564449333260a1b1416581b7037601542a1817c8aeb17b42f786971bfd15ae2b582610e1515ce9238c5c8ad710c42208eb4889b00f46c0432d80c2061e08a807e81bf17742dd85c30b82037c130870b29f20cb4229856b030e0bdc226456b8b76170c2e082610e161caca7c8d0e865b170c2e082610e16037c2dd8dfd05ea0c040c38cff0ddd08f619782e1003a2e8a0c3c55d17bd037e2e085c30bba037c744843b0e16061c27e8452830f00c42e085c301be3a242778b830b86170406f8e89084e39a40c38e430ad636740e187330479061e06f84fb1d11037e68d803f0b82170c40f834b1a3e16fc2b585730aea16ec2a8855d0bc6390c201883f108e21843e7881908464b24218804f0e160cb46f7947306222e0c09584e709ca4c140ad879f033605dc286818710be037ca8048199a3600fc2b5881f0b82170c2f18e43080620fc405834b0b7e15cc2dd8dfd1a424bfc385832d1c6e1a9c18882e1003a0932196c03f080620fc430880b02524c141658185065a2064278886f170614342724d2186460cbc71b81290595178e68d803f0bc5347e2ae8d1f084634722f1c56b0ae6178a68dc5c10b8615ac2b985dd08a613fc0208e430bc7178c9994d0f9bfa33fe0308ba2847708ec1654c5d807a05625efce37084637ba5c1c55d1c0a108c75b48718bba1af242fc55d18ba14dc6ce481f8b861704395c25f0ddd1c2e2ae8d4b084634ca377c55d1ca2108c6f946eb850a114c0078d4d09fa3622361c6c500824cc235ec4ff08a517e66a68d888a0b125c28245f3865e0b7a282c55d0d0e17d2229c00f1aea114c1428de088a7003c6ba85f90a0a114c6f285f300121af42d083ef0fc621146e684331b860104239925e88a7141422946978ab6157404a846c8a0b17bc2f88dc9298a36ba229c009001e35d42ad84531b9e0fe496084f51b66370c2fc85a11baa11f41fe883f245a1af41f58579108e1fc42d0827f1c6636bc16092e688a7003c6ba80090a0a114c2fccdc90fe63732229c04107e2168435e8d1b0aa211cc92f883f108e210491692310af21fc4452869b0d2e1a7c6d985f91b5e023497388d708a61154118861f24aa0ebc0ce83910ca619ac40f45f984be09541308db71b563a8c69845f5823613622f9c55b0d261a546e78e5d1b65157e10d92228a2b166ca7845099e363c2c39a8e8489570d8c0c7936907b907560ea8bfe88a314cc688444d89fe390a208c3eb1a4e495c47541bd8d261b0a0bcc02302d9003e00781790379075668785371a2906f6a6294c682f3003c71f846f007200242d081bd108e497c0bc41bd8ab6003c2ae85ff08da008c04080131c7e11bc01c80090f721fc40598d0505ce06cc0b68d231ba905e62ad800f0aba17fc23680230102004c71f848d0012028c0fb81ff1b863a740bc87b70fde394c682417988de00e405981c51ccd04ce09d816c82630eb472640ad99fe497a02cc21d0f2a0f849469328801f00242ae8515001e372405680591b8a108c2188dab04b634c202ccde51baa370c2ce803b1de620fc9188479010a028c0fb81ff03aa016422a85f50be615dc22886bd10920fbc2558dcd026604c420d8053088234c2098c59d00763bcc41f841102621e7a099c4db0a0504c60bc859d00763bcc42188831142346c2a8855b1b9e0fe49608db3026206f436e8132837b142c438886d0fbe22640de855f0a91016635e859d00763bcc42188a1107e21241f78d1b0aa2156c28885171b9e0fe49608db30d2a17e437586ef0af217cc226889b10de1c2c284850b00b21062385c55d19fa14dc5ef46bd8aba170c2e08dab084637122fcc69502671af43998dbc825f2f6c29b8cf4815b10cc6e6400f89fa378c28a800909e63b041f5859f007611fc00780ad1d963b6c349925f107e15e42ae85c30b8237fc2118eb0815b00242cf812f04c202b2097c47f00761dac427925e815b13cc6ad84411dbd003e279800f1d9617bc2fb8efb05023872007c5771bc61454760847f007600242cf80a30aa2497c41f8847109221843dc872b1a423b6c5c18d51001e139c005812f026617e432680ad0e1603ec057470b90be12b2056c47f007606f407e80ac8bf3156c2ae8cdf18063b52007c47f0076167c92f883f109215740078c031d62108c12d8dfe801f1c2c690847f0076167c92f883f10c2212442383eb014615447788d9509be003c07180830bf136566ca8ce51dab3ac4215849c801f157426f8ed5001e3ac402884231bfd17e63268d21014615442fc8cf50dd61bbc774889a9de31934385847f0076167c92f8843114215dc29a86bd0dd61bbc3f3889b11163ba40f1856897071cac5c145f98c9a128c30785f89dd321742564d958aee15c46ca4ed589be10443cf4b8388823b22395c51500121cac1308d6f08823bc2395c5771bc63b0423f803b0012167c92f883f10c2144427384e102f20494918808508a2210c44188a1108e1ee4051872b17061af439982611a81)) (q (ReplayFast.packedGroup 6 0x3b2e3c78ecaaa4b15042998bf0aa47186465c551d843a084410b8b0ea223181413e418181d2060403742f185e24442649ccdb17960ec46495517a286411417c910a99a32f3c29b8cd0aa17542c8ff82d906e224caa85c9c114520dac49e4bbf874e0ecc1da8bbea827504c46c550996be082c5e455018ede1d9c3a554f98a8a14f467554f18d9e21c2a77c60308d1538e048808f040d537e0fc8344a9bb05bc1a453bf8e0a14f40cd93bea9af14fc29a8c52a94314dc0cd924aa91f07c41a2547f8a864dc46fe545f8876126aa1cc34b0685508e1158348a827217441c54118b0e163433253bf83964efc808540f86c60b626eec1991bb950361a2834303024aaaa04c88f0ac937461b894710d7637429fbc6bb0d79349e3c18d26a7b3052c0e44d278422349a9ebc04902d94f2e16783a0a78b089c1158342a72b4c7c37d4d278772150c35d93950ac92f7e2e485ea8ea736ac1d88199281d1bfe32f8bde89d313a469346fb8dfe1d4c37d53b38dba1bf29d1c78727454eae07b8206a5c308741d992e0a74714fc2b05395911e223446488ad0df21d5c808470b8e16158a6e6cdcd28723752939d27328f94e4e0bb8eda98e731cca595391919222b4411c6bb10454dd6a8586f8a6871e342b453378046007407b533384161e0c2a18c730e7d1c2e959870a90471ce43ab86f890371c1441146e387961b8c40d9490a6630b3c18f532f8a860edc7425253842e494a986c14b0a054c1616792faa5ff07e41a4432b82ea0caa970c541266d4b263c692c8a5971b7428652c9842e4e4a960c7910ad14a660ba818ea4b71e442b052598ef61de43ba8349072a081a92ac6df06be1bf2929c7911c9a15a2922c40b0daa16e2920d40d031d48ce3ca93e0a44749040c940b1838a02c28b6c7350e6245b290ec47308093c5e01980411ec13c46a6b87ea9e07477c8118475238d3bee1078ef9876e23620f0c8751065065637f88cf0faa06460ca81e103213bce1868d7c8acf1e1c2b34ef18f1e3b6a774c37316c13b6e10a93d69dab01b49554ecb842a0f7461886fc9d831e0c35d86f880bf018402f83489d6f1e3410b85689d6b495c2024eb181624ecc1fe4e69843a39a2751c13b05c13a2609b816c9d0b4ca4946883c9cd31e549ca883c816b0504276405780ae15a2058c0b5000202c2729d31f0ad1394641186fc9c9b224445a866c9c870a943324e3d82ee4f8271bc69502520b322f1c1290bc51d3e113874e9c670fac92d42c78d3e0b1a11cc2f10471388e1f7951c9c3b0c149704e17842e4d0a709c21728bd383e2d292548507020c14147f786161fda705c4731c2d381629a947e9bff192ca844dfd8422523a6fdc793278937ce10c93ca8acf0ebc2b34def87aa491267fc21119fd2e0e10d8b828fe714dc3f94de98b3e4d026f0c03b1de51f962d287e49bbb0f34a714dd581ca508a6e6c19d27b1372610c94049b8b086c9864dbb879a4a6240ac78d102936c62d683fc9b5f19646ee437b80820dea6d5c3b12941367610793aa91d70fac47548e987d623a241ec7951079134e07584d293a7133c4e94d958ab648726c9c0551c1536066c08d93141a0ea44c64d9387560edc4b64d8193da28ac1d889709afb16b4a6f4d79810617c41374d75843e4dd26a6c45b01de13026a5c5c90b961dfa699c5cf1b750cae36f832a9a6309cc7174d27834a14b2691c60308d9019e03382069a43087c07482069a3f17c49194d1d83ba09547114d1b8d560b8a687c215031d33fe29b85649293251c4a4859699bf22044324c83990611f42399188990745f423b917698bb0e9c1d48ba897bf196c2cb4b8381b251949a648718ece1dbc3a2486f8ab6504242fc5332699207e11092a69033192473647f383361c2a395c21103951c2e10881cc8dd7083ca0946bd8f1a51ea34dc89710764a222f1c6950595170e3c6821719064f022dfc51108f22f522bac55b0a8214dc671456b8ab62f4c5f3853317d1125e29a8b72865b04ac0948e3c83771a9c36b417d90e205f40dd817d00aa09840458d470866355a0ddc5a1007a13c427d8e971cce36240958d8082fb097c2ee81bb09fe114c01f859f0806211c3f8805502fa115471941bb8bba06ec6bf800f006e167c196812b1b02392a196c1bb0b3e13c42ee8d93001e00dc20188470fe20cb2248c86b118d0cb62ee800f0b3e13c46be8e6e837706ec02a84f104c2022c6ad41bb8bba06ec27f8453007e15ac2cf8403107e21841fd8055081e0984196417d862205f222ac2f5060e38c20bec77103fe1a9c19782e105be00740be432d8116111c6b087f31aa218b469b832f06220df20ddc25f01bf01541308d3b0117010c19640558bba0154229800f1af213cc70285a10ad60fb406f808b1c261a4c27e8dfb0082100c41f85790aea1bac707408b8bba1af402ace090ad6170c6fd80410b3e100c42387b9107e218491880551c0a16fc68e855b0aba06ec0458dff08ce38fc95e80811c1e35e42419252811715442ad855d0a2211c42718ceb09ce337c2bb869b08aa2dac677808b042e1e3425441bb8ad6170c6fd80410b3e100c42088a5108e1ee43e7883f10c248c402a8e050b7e34742a8846f0bc61c2c6ff851109c6139c2bb869b08aa113c0458e01092e383c2488155037612a4335872d0c351c2e02a8e050b8637ec020859f0806) (q (ReplayFast.packedGroup 6 0x151a227c5590aaa17bc2274e0d8ab2155c706535ba6b658122a4c1c10a9158162aa85570256138a9e7d23110fd42164248de693ab014c20b42cb8d3e0b2a286d2c113aa143283cc7310b4618720bec0e502f941be31593ce9cf7084c03c8e7a9ae3027c6b846ada10a41bc23890788d531ab4354877e8d4711f46be46a18d461a843bf555b84321e3caad83e0a6bf03949af5581876e5602b01cc59031d48ce1b69232aaa318bcaa856018c9219ca9c3c219270d57fe10c8079270f4e1c083523380f248ca965c177259557f63c894929acf1e341b28d670d7920062f2878b01b24a6c4008dbaabf71e2ca49888f1122232445a86f52bf31d6c33a55f786e24a22afac02508d551061e9837f1a390d361a69440962b120458a55f38bfe11b22eac5d50efd57c607294d0abdf089c153540ba8160d22af6c21907bd5346325867310020a5a0bec653284205f414b52478ab20f3432994d1052d054e92381529d0317947404c3186de30c2af5c6410e9957a63038464abcf179c2f492acabbf1b4c3a64e998f1e3a62992c14b2649448e9bb942102fb2174403415d82fa00220abc15d0006055a772c7911dc912b622586490f0a186429c87050cda22e4417885d0a3e07a42564cc3825604a48914c8f87ea577a5e1cbc3191e0ec4661556d87562ffaa9ed56d2a7957963c8878719b5578e5e48cd70a7a3332721cd091a2a14f45fb47f78b461fda302c6051c855636307958caa971e34aa5552b8f1654aa195c35f065512be32984ae89d31c5c2744ed58bb23b52254c559095150ee1ea943a82e305d40b855e18da60c82ac5d58b2581577e2e88596aba7577cae98cb8abbf0dbc1b98b56a14f458412a90a6abbb458c7f58481228d576e3c68564abb3094486a55d788fe3faaaeac12f19dd574e1b68b70aba309943fa8834ab9f32dc64d83a917b1573612a90188b93172433255cba16e09548c9536983264da41ec55c980c25682ae3c5472b8b2204420500f88e2403aae1d0b104aa45faae0d1c904aa4332adfd02d04aa41b2812cfdf04aa4092aded0c504aa46d27eacfd504aa40228f9d1f304aa4382addd0c704aa470292dc36f171521a63c8886924b556e61d48c989ea73d4c130825321b956de0728dba8ba7174c12448bb917655faadad0a504a63df23ffc5f70ffe235a9b1c79126c619caad6d5ad2afd56ce3b787670e9156c61678656aaeb05ac0264e4d8f2239342b24e438ba6390a7abd57504ba09447ab55759f0e094c85650e3a1ae094c7da4fc1aaea438c1298fc0aaeb098412a8f56917722ecaba55afa71656b645d957ca9db0234a7655ab870a0b1a857d32d1af53d4e7a982551f793f761298fdc8447088c1f34f2d84ba094c8574f1f9e3e095479654439c8a16b40209442ab5308fc1bf559dab3a0dfa9eed3dd1b61569e45087faab4b0c84acec32f063d47de2d091f69eab42acace825f04a23d52aced59d1f0942ae12e826104a642aaad1c5a10b4e16b48e355a18ba64aaaacfc5d305424aaaacec2551e913dd634986951ee9566e34a86c4ab331a4c3625597ab2e3e5c12a8f4aab2f094c13090bc98631794618558987525622768c7911da15656aca959384ba564aacad0a704a63e0243dd59110f5564e1288f50a12b09841299094ab23098412990d4ab1f00f479d51a7a34e016c865558d8b4a472aab7c08d04715426ab79508ab171e4473255898332397aac3c791042e4f9aa84d51d2a1130c63c78c3107c1561610e9583842a253aac0c19b0a6e1caaabfc79307c12d061ac8371168155f63c98672aaf7496c9b0d3610ce155e63c893e6aaef08749cbc795272d55d63c9866eaae7115c26055718f2619bc45d938a824707c41008122aadf547410a820f162d55b6ab683ab076e2ee2ab6cca707522feaab5c705033614f428e5271a50249c49fa4cad874e32b25ded56b07560edc5de556b98020ea465655698b6a06ea9b9c47522a5476e3c68e530d7946be5548aee8ef71dec3bc860504fa550c04b8206a003086c9b94b3fa002476c59f848308fe46ba9b9c0a90a824dca618cc310df5559e6188ec09c27066c709549d830a1eba911c177244651ea963c76f0ece527293ec16903b52b663c1927c9557155c36e92c695532aa455583b115b155962a1924aaac71864a5946cb8d960c7aab0c3ad075e2f3aaafc3b5075e3252aa5c78f2a9530a606d80d91851557602180d0a77f0ee49df4aa987560edc554555b986251eaaacc3072101555e2fd8642aaab14d45e3510ba08a0bd48855553843a15a2aa8c63d0b2d53864568736a5c31e5497040578f1a1b7402b54dfa9be5384576836b152953861b183651545537e16c8ac306e22a3a56bc2cf29be0e82568cad729c20dc41af8ad095af2bb4551835715ad553e00b802501a1553620f806e9aef00446bb53bb8ede1d9c9dd554b8f06335a809c47108fe404aaa4c3ad192931ce2a18c72aa8f0b3c1925133a1060bd4899554584ee0282aa1c09b2221550615e8c8488a31144a9a553f8f1e0f72a9ecbc919220ec466b553b8a6e32caa9bd53717ba54e61d58bb6aa6f4cbc1d48c9eaa6b515c68b4451a8ae33eca2b8450a2630bbc8985533a22e0bdc8cb55318ede1d9c77f552fa65e2e42702c6191c094d5e30c9356aa5b03ac260552b8f1a1e3c66955298a6e333a074c0e900dd) (ReplayFast.packedGroup 6 0x134c6ed8a290f062864b42899d079a0fdc1fc85530422150c2b2888b1126226ca5c968c9bb75a144ce83f507ee19143258653144a59ec50a44cd899a54b2269c72309a6376c1fa83f72d8e196434384be89a70fd4b5096c7287e134c51256c7944208443c38a110a8a5a144ce83f707f228542b2888b111a215c95888ad1baa508450e871b13de2ed423d9692ad4328440d9802707e600641fb96a0a87f2844b42899d07ea0fdca1f890d2d8b1344a9656a181a22cfa4c7d6992d42263ab61c60f0c6e28943249362ad0b0aacb4256c187e60fdc06284a2ad7f0fcc1fb84a3167e2842b5ed65520854d763c580db0c9217949ae56bb866e0932b5cc21b26c53f761308fdcad6f48849a656b582ee2952b59c60f0ce55ac644d86dd122d5abe0f792a6ad5b5ab453c879115015ab63c5878d14e95aae7e08f530e6a565ab54c22107cd5a9e90282a6ad4b11cc8e8568585525a12b50d6a114f95a8e53a8a8123b62962b50c53714e15a7e3c5969d8bca39eab4dc6492af15a66b4c853d0a862992b4cc9850a6a2602987c0a91769286636e8a188ac74c3c2b15685855a5a12b4bc1690a055a56b3e8a1cad270ec4a5956919b0a2872b42c90d2d0a2894b458a1501b6288410d81070f822244afe4d8587ee0fe46c2568f8152157ab45c6632d155a364f787050e362872b45c3f507ee03d4263568983f207c40eb568789aa111ab42c90d00f224f2b41c3f507ee196426356038296580ab40c0cf094559fe32c84beacfb0694a15567b899612fa9edd44f27b64ddab3cd2fb0e2a0c4c3a451fd81ea47f2b3bd44924d2050c91f56758c324d8ab39c46f1af9310e1db8ba0977f2e845df8c42ace30dcc1b78b64acdf30041b98b1cacdb35f48a3566ba2ca0bec8cb5669859e0e02aa2c1ab2a89599e1d594b2accb148c28156638bf617f43bf566182ea0d7ca3e53aba9c64eaaab6c63f0c62165a655c3150701324e8c8917908fe3fe25ddcc932ada2eec1db8caaaadb0ea4ab655058afa54120afc15f063d597e239915281db0f54076809d040d325e1dc8c96973f1e645cf565da7224062b2dc085015d596601f925e9b6b0e146da8270a4e70dcc0bb927325954d0e12e8f90a67b15049b152d584364d0a337c73725aa19ba0abd33d02ad379e2689616909b21346f35657874253cab2ac2f706120c3481e5043a0860bd4183911ea087418c1779042aa3305d4a8c832aaca708340549414a71b0ea49c652278c46489c9734bb583320ec40e64ba197422efcab08bb4aca302140e284790165593e07c82b8ac9b1aac172564b8afe190aa67d211285113ae349812b299d06a60d484eb0a5557e614f92aa9b5b04ac22683070ade36b2081c10303c604223efc78b106a20dc46488b52bf21bf21e5c3cb02ea1f7ab24c6b90c2a1cdab23c789033614f472f54b781b652dab22c53308965902b21c6e5068e0d241698380ac8315949fe851eac7f10ac26355638f0a558a9b0d361269958f60d292a12c770a140ec563986de4a22b1bc23501b2192c4709635a7b6041ab19c64b1ccb1e4473295fca7ab4f5480e563186ce0dcc16c55f3861e0e024a1ca11141e00b249fc943127e00b2132c5e504c9503eaf9940f16e157ce1b28371166131660c8821518b157be23783f31bb62cfa165c13505954f568dc848123dd4e468da848123d54dce2ff846a9e173fac9b991469e0f08a41434ee9893a57cc2524ee3807208c4a4580aa9d9f16bc71086429d770dbc7744e9d971e0db466c4e7586da56b2710c5850afa17aa704c5890b0217aa6f1c58b0b0617aa6edc58f0b02190a6ccc2292bdd3586168834083a7511c0e94d5d83ba54846ae4d2d806e06fc0594d1f876232323a9c3d107a60c3c16e4681842a086454f42bf8be2188a028c0511d3a10cc771405180a216b46ed8d61057e199c6f186810802210445286831e0e497413f8e208d03156c2ae846f257a3b8c767868108e63c1a15fc0510aba0afc23785f51dc50afe6ed8d610b5a10044238de304a61fc47048e450b9e4a9473a8f0a80a301446ed8d6080a336649c88f0b2c623b3c6f180511a5a3a72028d4c51c42020c2d5803900a203f423784811c7e3c1a07ed3d5080101462ae82531c12108c75d83ed04c200e46f194c51c42020c2d5805101f203f4771868b09b211bc24484011e0e20fc2f88d1f1c1e48b43cf8271118a391458a82bf0ea558c69c88f0b0b5636646f18d2d1d3a11d420088470fe2391473ac3091ce934b621a8ee280a3157402880531a594e466f182531c12173c952868b1dc523663c4836511b220d49c88832ac5f1a4c273562d8b6e5362247c48f00960342b15c22103ad58a62a1821126a94a36afe928d2afd589e1a5881eac37087c06181d8835b06b4b0d5609808658229f7c73b27de54fab12c5b50c85588e22b849aac43028c24e561f835e1c7c1d0561d86964a9ab07c3f70b6a583ab0dc1a9005957d6afa8596a7db1c4c29853d1897e13043b793ec8e3706bc9e847178e2e1c6c2cb56198b561ccc18495989bc316a46f0561781d61312b0ac2991da9584e1558ed4ac2317f42ff8528ac1f17fc2cb560d807222fa9e7c44f279e581a91ec8a3247938ce70688491c65582e6c884f31ae50b2634a82f70591337e2aa85570d26581c66f84e0ac0f15542a99606ac13025401656078e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x6d61b9818e830b05dc530410182022a244af86b5036a233c1b98184836b224c75b41858d7a2982080c6b50f0e04040c29685036a093c496870306e21be446788932aa5093e1fb83f9076e4cbc2a1905706e21c043828529129906d61fb83f913160edc2a190570e021c142948a6c830b36e408087870d6a0fdc1fc824f0a52263c0c284d32a3a4ca4447888d112e2324456883b036a262c53683b7177d06d60da892d0e060dc437c41b5876e3be45df83711299061635a84e707f20fdc294878712e6085c2b2888f119224441fc83f70a521ad427389730f0e06d41589303030a085c2b2888f0fa627cc4da890106e601e40c949f3879a085c2b2888f11921ad498181852496034c06c80e5124e244c1b986fb2d061794491418582960b9c01383f30032061478e8fa32ce603424b9c787129a24b44988cff042206fc1588891280e23e2127c7870d6a1c04127942b131e415c4b9894d125a24c467f8211076e06fc44884d30f820ac4a0288f892e71ad438090570f0e085c2b2888f112223243e08911076e06fc2698973136a0ac4988892701b203fa4b9c7870d6a085c2b2888d115a1cdc307888f11921ad41b986fb0bba0ac499593032d5524464c5870306e61be2381c6dd12f9093e3b787010f0e154c1fa83f7032e07ec263824f0a8624b44c5896312fa25e410b83cd02ee1b74381424f83de1d8c38086b520ae093c2699329076e223c496898b12fa23241b886bc849f00842c492a706ea093c15882b326064a947a947038ca63902273c3f307ee0fe482b87010e0a1c0c2948a6d13022534999814d22fa46248cc94fd09cd04066dc86b5029628d40804729834658aa080d67d02961e1c0158021004e00640ed93190146033c080894d127e23e4382821b26aa15944468891115a1f0439b86190e52255cb1584d31b920ab449841018f0e085c2b28897107622443e0888d115a052c0ed80cf01464c64b3e81012c5624442698a6d147e249c3828dc90e6e26d430c82ad150104063c382170aca2234456967d034604049fd4911ac5657dc26941018f0e085c2b288910f82222c0a581db019e028c98c83f30aa60fdc0cb81a30202320c394c619034659f43948a6913fe0acc842410193e624441e4897302011ca60cb87870e52068c0fd86192c8a27dc5038a490756482426996272d4527deb4182b3210a27da080d49d020136e66dc816920b928d6b3e8a352c3b033c0ed54e1aa1a294282fd4e1111941760ed967d05ce033c82e8a358a6a14fc51a505d87e6510c8354db989fe36e282bd62926aa085c4964db98f0e0fd41fb83f92c3a416482b8db920ba417c2a19699125a50ac2948217032e07ec380876f098e25f42548978ac3b1e1c35a83f307ee58744c7906b20ea5afc4968981042e1c142b2888d115a5a8439b56bf87ee41d41f9906b0f0e1ad41088565111e223446488ad2d421cdc3ab870514da1be41b9894cad430b9c2398d7cac3b1e1c1fb83f90e3650ac29481ef0ec658741d883ab125a262c4be84d302ee085c36e92a706964dd2b0ec787141624dc4b789fb0dba05dc10b83b726ea587426956958562134ab48c3b72c8d5a365c1891694431a7c510551b81d6131aa1fc5e524694fee39b93ed8e0e1c144ff531d878e0f34b4289aca44b099c14351238c92192c526ca472d1626b24b9c0db01b225ca524ca4d0c322922726c6491c9942161d584d29bb70c24a214dcd81522e0a621c44b251d2efe38287890e7528be04285f704e128b60428475007216b42fb925f2a3620fa514c3c7079a5a144c94a2583fe1dfa0fac0410b5a11c40fa862c944304d4166c385059a48949734a1d83460e7250cc11f260528563d892310ed527be15984d29387310c5df49c1914a1f92482c0d901ca241442c89c2934308543c7931c933b421441f497393425a2c5174943ad1626d2486c5a50c3e495c2004875944a29923a8c5111c051c2e2998dcc89a7288438584d3145a00ac010802707e600641fb8859142a1d444a184d7121a26744b9821110e926766c2802707e60314774490d89a628b401080190056009c38588590ea2250c6c28a1d09ae28841f985371dd203144b94875ad86126a42cc3f507ee5b123a8c4d3145a5a4450a8a2109a628b4b42899d0a66112c6ea8dcd10b2215c4f7887511161d444b993fb04ce448a3a8c8d30ea233fa385d6850572134c5168021003200ac0138a19128618dc3cb890d1b0a5afc50e80a31442086c0678973033614dc385874b0e9a1c5436989ef075a2702512c3f707f24fb250cca1909a628b46c296bf143a1a1cb508a20943311bc2698a2d121a009c00c80d10c721d3435a86d3144228a450c84d3145a0fdc9d48a1d043614cc3c68565111e2324a8586f8927b086c08244d3927a288426989730a6a5a5249ec93d0c1e28843c39685133a5afc0518a252cf62432512c4d3018625ca508ca1111b524f6b42899d079a50fc510893d1bb6134c4b9967d143a14d45128a19145128963c38553113628464498560927b2884508893d144a134c4b99685133a59f450e96a12d1a222c42b8dd5099e2852b50c3f72cfe525c50a567f87ea0fdcb3f568da7462882b3dc0d928cb086ca328564927b2884b3d8217127959ee51084d312e659f450e85352d0a2674325936289a7134c510543f87ee0fe4383968c89a7) (ReplayFast.packedGroup 6 0x1b5c1f983f507f2137c27284d3049e1e0c35d8101042e1374b3e850302965384a8685350aca473c8e2888f0fa623240c886fb0b7b267447444dd80560fcc00c83f909b9040603985930b021b5c01583f300320fe426e83e90a1a137c27284d3049e1e0c039831b079a59f4326864b0b7a07940808a6510363b02326c2b314e916f627284d307d2143426f824f0d761e0c039831b0b26160436b83f307f2140c0a581012d6a4dd2127c98b04420acc1278a8114f259f453682170a6a15942de83af1416068ca0081d90186249a2ded67d14da14d42b2888d115a1c141f983f71c0a1cf451f860f2d01139626f807307d20c6c2c985810dae0ed4272864d13151396a38883511921e2435d947b09c9137e1f985930b0201cc36b83f9003200ac26f450d87d214348ff968512620dac4da450d87d2164c2c080730dae16f44ad89b50a1a5a12326d67d14da29e429a8e848b7b0fa42c9858100e61b5c3c186bb0b7a0ed432686dd28f63744468883b107a2542326c5930b02163c2c4894909cb0ed435d878307e60fdc1fc8dd109ca08543ab870311b24fbcb3e860f0a06052ca7085392d0228ca2dec6bb0f060fcc1fc9685126226b44d28217261a54321f4c073126616f4b428993063624cc32682d90f0628a44e68217138a05dc482869b139214d4a508565111e224c3e9886d11920fa234dca2907ee0fe438d967d137a259c0cc95648c9b0fdc1fc87070e0a26f438d89c88b7b01cc16c8371139a1a6c32643e98aa61e0c1f486dd02ee1af49a293c12766226ca3e86b90d6e16f2326d3290a6a4cbc4e4967d12cd1436a388839112613944c5967d14f24de453644e580560fcc00c83f909bf06cc26ec16d0a0513362c985810b1e162436e8948863758c44ad836912650abe6c18d9c81c70b3c18b40a587f2140a039c0a500e629e40718a7513de254415a8985055e29f43c1891f014e57fa157c34b06e2134c3cd881e81c7199c03980a5130a05a453a912314fa29e43c1931d12a20fcc1fc967d0a06299435a8a5501c61c1436e8899113e232440486f906960dc41af968509a6279c4d6962b103e07e40fd876524120d1c523823326bd093e3c28783150105c64938a4b01b2250a071c5570aaa2942052c07314fa01cc052895114f228e4127891f01c626b40bd8a4701ca194c0b8417b87ea0fdc26640e3849e247c3c1820b2d6a0fa41fb83f92d165a1452383b706e205ec2ac8835107220c441987d30fb620bc4568d0f029a053c1578a75224605c40f480e30f620c6c532871b14060404a5c431b8a7a4a3ca2c8d350399093eb5a83f307ea029c0b8875b224629d41278a470ca626b4b4283b706e23b2c77885dd00e25a1a127c4cb2cfd05ee1b88efa82e31e0c10596b5263a0fdc1fc817114ca50ac29481970e022aac52a41718f06082cb5a931d0aaa1c140cd81ed1136040636e8a54814f036c06c8a4c814b01cc05284d3076e1e24107854512a229e41b883dd107220cc3ed88ad014e280c9879563123e0ad453a40a787e60fdc1fc871b14ca320ca2c40a5836611bc013801907ee0acc15880d12bdd01ce052824f0c9a040403980a72d0a134c2a1878704221594445881d0366154c17383e902f629b44d483cd09ba052c0a7831b27da27fc1d88dab27ea066482b869504d205c43d782b101b2246a18dc5430f0e08442b2888f1192205c3e9831b13c6520cb30825b24a90c6e1ba82cf063513762a18373268a2942209c3b1264505ee2a187870422159444692b107e60fdc1fc871b0a0650ac294814b032e07bc3b181cb076227ec953834b2689029e2a187870422159444692b107e60fdc1fc932f06e229b438d8a0b264a140a039c3f307f24c342a187870422159444692b12b025a142698073136a0ac4493940105662a02039c7870a86066c1088565111a4ac4ac096850e0a134c0bd81c9014e222c439928f010a1474456888f10da1f4c1f482b3082605dc96584dd09be063403980fb24960f343af89b11cda4d8c3d596490b8217bc3f1441394b250044d2417b82f60ac4159892282f71e1c2b288930aa60ac448083cd0c965ac2052c24f0c9a150c3c382110aca2234958888b10e60404173895b12fa104c4a6870503364a3c052851d11f205ecac0969482f7256c0bd83b72d2905ee3c3821128fe00dc042817a88270fcc1fb83f90e3624dc28183b10332052c0e540a58a861e1c1088565111a4ac4445887305ce1c140cd928f0a3a25cc05380a502f65604b4284d312625004159895682f7150c3c382110aca223445681b307d204ac0df815920ae1cf493087c70f921adc2f788610af21e7c45284e50db605ec209850d24c925ce2a187870422159444692b10336143c0d9948503920edcb42897309a525f62a187870422159444692b107e60fdc1fc897d11f24c3c05489370e3625340cd93d90a0525f64be8859128925f62a187870422159444688ad2562222c439885707ee0fe4621894d0e3624dc1d88bb52d26558c23d895728420abc498464d82020fcc1fc864d2d2e24b2326c10107e60fe432696971315193632689118fa6223c75b464d82020fcc1fc83732d2e24422dec0310b7a04ac92787c7109221842bc84e50c9a300c9654911842e0fcc1fc897d02ee139e986818e849f257c0c28a89042e04041f983f90a06052c75b888f0fa6)) (q (ReplayFast.packedGroup 6 0x1cf21f9c1bf1b590c6e3c98da6856f16bc321424f843650520dac7c1106e0f620c6c1f1254d06161db932082f71e1c06c94a082e309fca36414da41a3fba080c76d0e91029e8e0900908f246b2052cc83231a4604238919e80e70854abf402b86b24a2200cc01914f200acb5680a513dd00ae00c895b0056249c1098569014a134c00c802b124e01cc44887c1014e28fc08080a30152262c0c2851b09b9040600c802b124e0294b4289b501b2256c1098104814f01cc05284d30032361453683f307ee39c4320871509461d3450580a3019e1b4c4c582d9075a5212052c0190056249c4ad80731b0a29b41e38101014a29e43ca81711496036ca49814d136a518c0534171803229e43ca895b0056249c109968b136a15a40a6c0190056249c53c879500e60404052871507ae256c1098897280220ec540928926261b4ca854101803229e40158019029a05c4080414d803200ac49380db14f204061e383d70032256c0398d8514da1e54734950b030a029e52e8e13131500ae00c802b14f102961eb801900e6282c98583a7030a0b62015c2b109a61e54aa988971076238c944402786de3a6200cc027003201cc2c985810b1e0fcc2c483f5129200ac05280a71c12111a053ca59042e3614528878d1d6e22443e088b5014e28cc2998a590f1a0404307814d14861794726414dad164ad44d24101946614cc52c83f307ee2cfc05181012d162164b4689a4820328cc1f983f70bea2cfa053c3f307ee135c26489171486036c082960101464f92052c441003201cc05380a51465029e1f983f70c82126a052c0710032009c2c785890b02164c4a4821700e6361452883f507ee3adc44887c1292e290ca9684c126ce245a015c027003201cc6c28a5107ee00ac50c80a48057009c00c80731b0a29441fb802b014b1334b3f8a33292e290a015c3f307ea0fdc26784d5087e290c5198533089647348d58fad0b7a4762013c01914a9008610e8d66803301cc6c2802b0042009c00c83f507ee05ec26f80a51266253449686d30336040442b89510f1a14dc0539531029a24fc0c6951b128906366ea82ab126105361f983f707f2140c0a5924d09ae5882053c92d11f2029c0158021004e0fcc00c83f7014602a4127893e814f23e46c2894d125a029c44b883b11221f0410896392d0a5014498410180e636144a6888b12a2029e3c68cfe814b137c0398d8507e60fe40bb82b70da602944c0820b014e1f44281814b0369029e0398d8509be02944c0817b10d64f046c28a650e460dcc3c6820b02ee52948ed8057029a58bc2ce8861117a5662052c073056e137c05284a906360404369817707e60fe405387d1261a0632053c10102ee155c4c2931d123e066c05387ae863712a4039831b2d2a05dc4d044a9814a01cc25487d3106a139418d96950f1e35aa254c0a50952139603c891e895301cc15b86d302ee0fcc1fc831b2d2a4c3468740a580e60adc369817707e60fe410b80a51222139c18dc34b06e2088c26940a5856e137c03982170f1a1b4c0bb855707ea0fdc052814b1d6e170ca52888f11160c6c1a583710fa621b4439819b0a6e4934b4284d3031a4b2c3cc83e703de07cc3a496790e021dbc46984c709ca528425480fb122513961e483cd1331029636983f301490c6e4478817111623f418d84e50f5e036c06c89792d16258a272c197033a25bc97d930505760cac4b5431b878e0f34b428962856f05ec4e6831b056d137e0bd8073030a24cc31b8073030a273415bc17707e60fe43c6821723b6529435a930c830b0fcc1fc86d32d2d05ee03982e7030a36144a684df12a218dc28985612d0a134c49883cd0c9a23e415b817b25e25b044ab89370c1e1c34272464d8c6e086c32691da8ac308748ed86b52bd5144e03982e709be18dc0c289510f1a36144a6802b0042009c00c893f0a66158444788c90d7a1ad4289874c8c9b1ad426e463786965aa4a85451380e636144a685330a261374142851b89fe076a289c4d32a160162286c28503b5137e0c2807305ce00ac1f9801907f205b449685030d6a25446c2894d05ce1e3467f888f11920c6c35e424f8c82128a0c2c17706d61b740c284d30f1e08541278c4b09570dac3e988c9031e0c2c37c424f842a1e3c1b583f307f20f7425588350296232412786f8830b0b9c039859300560614110850d03ae5a240ed81a305c65aa41eb968509be0a149fc450d80e6061417384ff09b9139636e85570f1650dc32586491345137e995942889bb164c01587990e921c54171876d0e9a5aa41eb9685050a4caca6744cd87e60fdc31b849a830b01cc158818502a223f44c2878d02ee0dac1f4c07927c10616158810105ce0064015816d02ee0dac2ab83f307f2063c3ea88cf030a1af4127c6b50a0506161588101130a4c7448f80a72482065c0cd88748203082c10988fc80e7164c2c080730dae0404544824f13b2257c53083d72d0a00ac1f9801907f2140c0a5816d056659f4538836b030a0fa43e8818f042e29f21f4c9b9150a192c3c5855507d20f341fb886b0fce4f0428d851323ba0c248c443e98dba2982127c10100e62764544895f06d606142c985810dae0fcc1fc84d30f1e0854b01850282030fa4039831b0202256c4a884cd1d82233c44987831a4e24b4b3e894d0a6a1582080c07307d20c6c28685930b02) (q (ReplayFast.packedGroup 6 0x89c114839f073a1db497f481582122084159881512522a0c498c21b12371e4447cd4012bf9205648f82b31042089c40a89210436246c53383a5140a378c49888f90e6a0ec47e08987050a249a48dc21b0b06162c29a85eb11f31e1c1158227045224c47aa88f9139e0ebc1dc8a05143a261a47cc34b06ea29fc4a989e90656502240ac91f10420424113891b128a24c47aa88f906ea241c49288f7046a179440a49458566378a4a1c0cf124d246e084864b0f0e089c06c821b28024a04a4c893301465054082860f0f865aac45c891a9267042406c864b04520a1c307867311721f0c94f894b1256249e110943c9247183ca63491f803e005c03f4913844e08a4129908891f308ac1148903075e0ee44848a1d11f51f4611582290fa1208648e894f00f20acc53d8a77123a007c00b8a730f0a01fc4a782131bc6089c7aa834b0bca490c52946b780fe160c2c585eb1261042608489230d6e0aa450f46b79042042435b8923148a0aac48e8219055a29cc3c9938b107220dc3e189329043248c47c81090d6e2084500891f143e0eac1d48a7b13060aac4898926924704241558922926722d49cd492382121adc48f8923126623e4113821d0f2a15a444b883b25120d2c49bc4411ea924ce47c85830b161a2c2f549239216284c513878d25aa224445a9365124519d62f286749263089cacb492f843601e49bf492d86da0dbc4ac4927855a1362491c2ad1445206e00f8583044e162c00b881a8f8b1e4432487c5289d247e15481089237177433a4917880e128a489c22704524b1c06796a691f3042415688f8922357347ec49058db20d22480c199200123e608482ab11f123fe11390e291fb23f411390a7044e576247ec2270bba097c85348f99bc6238e00f8227002e01fc43d48dd8456089c84f82552259226606d938690eb260c1d48a0090d7242c48483a911f520861158229073a0e7c0fd876f1b311f267ee8f1e8f5f0804153471b875657b236fc36d2bfd1ade07a86631b311a6e0d28ee8855f09547fe4109935604244b082af0e36266c11487950d3626dc35b87970c72265c14380a32b1214dc3a58713134d1a6e38d899b0f2a04244b0820f045608a41db85430d36265c1d2839f134e1c04b2393f30146183c783469b8e36266c0848961041e1a6c0519588832301e40c841099356042415786db133e14fc29989b7284a269a36dc0cf0c763c1a084c86b132e0abc38d899b056a23fc10c89ab0d36028c38d899b04321e542b288910f820abc113805902120d2c03890ab0d731a2caca469b855e1c6c4cd8f070c1e18e44db83ab0e0e4fca157c22b055e1a6c35b89970d72258436f86db0f5e1eac4c847af8e36266c1d3822b0e07468417b91188dbf08ac36f46db93560abc34d86b912c257ac4cf89af0e36266c10e8533134e0694b0d928d11fd1ae634d86b7132e1c6c4cd83a90d360abc38d899b11c61d3234dc2af0e36266c4db869b12c21ae44c88875107220c43ed881d0f5e269c1d289971b561c0c36d89aa8e07052c17c87028f5f1c6c4cd8875106622b41db853d0e0a40444d946b9936e1a6c4b082af04561ebc18f83190d7226aa3d7c71b133624bc1b889b28d370abc115869b0dbf0d2c3e4871b06c2266a34dc9b7135e1a6c4c8871b133621ac4cb83ab1c22208443589970e0e1c6c4cd83ab0f2620cc45686df0e711a6e3d782af8e36266c34d89b7055e0edc1d5896110d6265a157c9af0d3623e44db86b50e36266c3c982af12c221ac4cb88210e0e1ce446e883b1c2208ac1a58169062d0abe34d89b70d6a1c6c4cd82af134e240444c42af8e36266c4d7869b136e1ad43c983a5132e1c1c47e82ae9203237441d8d9c91fb150c4d548f98b2a160c36b48998a7a2efa43ac71b133651c4497486b845608a450e469b90ea25844d7886b0e36266c11582290cae226434d828711c719044cf89ab11b31504990487590ea226244dc641019e3c1a44cc71b057121d643582270b1608a406182870c82267c98c85011926047c952959690d71c6c4cd822b0452195c4cb83a70da6264242cc07f2b2d2086114860f0c320a1c067899e8e371c6c3af481b80fe1f8e2f595968faf08ac2c1858b2236447434185ea8e3724bc4d9871b132e08ac00f8229002e0ac415988ff00fe26bc6f180790bca1f467b483851ef11f2618c89908f5f08ac3d5c169063d1d7e158801f0b06089c2c5801700fe565c15985ea8eaf1c4c738471b845608a450e8961044e1adc4db83a5134e14f400f801705620acc03f8de31ea51c0e11590428df343041298f9a8dbf1aec4d943a5835e0e9236dc3b70a86084420995810e56265c4d3819707491ae60a586b9112e084456c89b28d73084441d87d71df6266c1ba8995253224ba35bc22b0452195a34dc7930146031c155899f135625844cb85412b11197632e82a68c9b1e3c9c345818bca160231bc375103d16f61088ad88b27082c6d585431042224ca01458f8eda1d94b5783a086571b7c0ba87d3102e23240c7832b0df216260a5948c8b030874324831a89234ecc24892ca8ac302549e445138f2a4e1a273c3b517b913964b68a010a6e27f226fc6390d1d13767ba8f7b0d3e3eea269c965139614dc4e344cd806a383a254c3b118990fe67fc91910382416a1d2c22b04521c7c1d243f7841e083448543f58a86) (ReplayFast.packedGroup 6 0xeac5378795043a1c349db88731116159239ec8151b0228ac4f68a1f075e1e1c1d289bf0ae649f2327c1a52c35147e0848289044e242c15c80d904361a0c34385652b224d420e4c1c9015e205428f8a2b12e227b450f864f074b042414485350a7e286c50781a50db60e92327c81514561e1c38381090512089c1148573050e183ca5988db105e4edc50d81a52176586c12a82b90d0646722b9c1090146030cb3d890a8a3f0724057851f141a263453d93851062087408482290c9e028c14385730c1e0ad4541864b2ae21794543464f8f2a154c08483cd0456089c114852124223f4c7f08fe3046a0a341c789eb120a1f9a290c7950212030c6f989288a3f072405787890a4220e441987c3115a147c32780a30e7a033c061873f079704241e58a008fbb089c566473f821200a400f8025002e087429f890f01b203fc03c893e8e7b028c084896d130614fc4ba80c71a7223ea327c1c90f12148441988ad0a3e042411482870c1e193c4c1821d0a7e25d431d8739930e192cab885e51311193e1148287102a1e242908833115a147c11585830b22089c90881db0ae60ad4b0d86430c9e0d04395c1690701193e0d28109044e193c11a90b5091242da327c9e50a6a27822b9c229050e20540848289003e089c00b82b90d062162290c3df270a560a28fc789039202bc08482290a3e1cf4307828701464c84500898301860f2a28fc707264228021d2d4ad057107260578815036636040e483a5033227b49dc8a00874b205405781b31b0207241d2883911b6367450f83f50f0e08442a19370874b205405781b31b0207243ed83a5103a20c446a8d9d07eb08a44f68a1f0e0e1e1c6fe892307e90e964498815015e06cc6c081c9074a4a0450f43a58fb608ac1148d9d106622b41d28a010a8637f439580a302960a1c307873f0d6a0c7cb2a89ba874b367441988ad1b564fd408487070f121f6c11481cd0a86151451b83a50e72183c14380a3018e0f2e69c891c874b07342a18545146e1cbc1d289cb0d7629da1d2c6b5041e04241158229063e052c0e380a3050e18ec1d28a73051a55c42f28a76874b11bc11390b505ee12346be90b0858f042414482291d7a0a1a11cc683050d07366ce8833115a1e240cc82292cce248c72f41c9902a02bc0d98d81102a28ac107939714f502be40a8109045608a41d2839f073a208438081970346072451589eb14de26341aa8235015e073411c851e839b21dc40b949114bd02be08481c9104227ac11a881514560d541158229073a068c4c683a514de065c1c180af050e028c0e683b304720f2c1158229073a068c1c182272126169c0848289004a089c00b92e70bee48b43f488a30c3a489c118866708de00cc15c8d25022a3d4211cc53714f50736107822704520f6484490bf10724b9c2d387db245a48f40e640af8706072441089eb045608a41ce81a3131a11240848235102a089c142823921123f4c9738c35015d08e60e4882113d608ac114839d034626341428109046a089c11c8fcd038a424a11cc1c9102a28ac1158229073a068c4c683b313ae0e0c41089eb050a1124084823506aa089c97385f7011a1ff43db82c7015e3f3c7e88fdf04720c547e240af8b06164401c80af0c86290415a80a912510b1e1c192e7245a1fa43fd880f039220844f58285021208d41158227117e212c01c8fce839308ac114839d0346065c4108815021225144a48235039225c41aa82c70a420a141158229073a068c40a8971076a25941d2857312fe165401482270e6a144427690da8ae708ac11382292142424c85483cb0be20234398823921c20c548184521874a14844bf42c7902a08ac114839d034625144108949039225c41aa8109074a25fc11a8197073e1c041c18287058e1124290c9830a6a22dc0f0939e858f25c41da89650456089c11482c71f9e3f347eb87dd1fa217dc04687fb245a08e440787e91f8a0c547ef884b117d0b1e4b883b5021225fc1158227045215cc01c8879211a4274041900b0ada193c1638ee30a422384404887c90f3089c11492e7212625fc2ca8029044e08a428884ed212115ce4bf87fd245a1edc3f485830b22089c01c8d05015e190c4ba86830a72437228ec03b298507260848815045608a41ce81a3128a20844a48235074a0edc50d853d039214742b947dd844e08a47e692e71fad02be0848289044e08a4237863b057203e4a7d80af010a42322b9c01904520edc1d28a1b0a7a0ee4084822b073a068c4108949046a0e0c2ca85830b22089c2c590931fb64c1c04180390ae61fa43f7922d0f6e28bc805928f219e193c43c95f5100a11bc47080ae8ae7089c7ed80391c8a22fc863850121c1147614283cb844e437a0e4c3a5102a0edc50d853d077220841158229073a068c4a4860f050e0f2c0e483f7056a031c5118619141d0f2e1138229212507262f882290c1e0a1c051822b044e169c85083a5102a286c2aa822b04520e740cb839f0e020e0c084869f0a3a21f43ee81c9047200f409480dd04620f2c2b9469f8d3e534c163494993ba0edc4b44945902a04244a48235128925261158229073a068c1cf870110420e944ee89e112d2083c29e964712464fca4a2c815045608a41ce81a3128a25c43c4835507b620d440b949112f5251611390bb074a150c29e8a62902b0ac440a48218456)))) (q (q (ReplayFast.packedGroup 6 0x513c4bf8c4112ed1e960cb822b045202bc32b8199033624244fe944f188227d20efc22b045202bc32b81df13e206644ba41df845608a4057865709961e540f481df01f2553c9e39321050e02a424186390e71132e4f6819912e1077e0ef83df021208ac11384cb03320e344b888fb21320ad4146898704a2095418d44cb845608a4057865712da23644f641e38ebe0f7c0848025044e08a400b84cb01b20a2c0f1890b056a10f43d284de83c7089c08483df09960a2c06c875f004a08a400b81e311f60ad421e87390f4b183c85b8d25050d078e08483df09964e1441c87db10621e5414580dd01c203640f18553038e236411383df02120a2c1159099051e08a40578657079a27c4518838f0fce1b7451e41c7844e08ac84c80af0e4608a42378641050e42fc05180c70be2169c0e388ed0c4604a401e873f914a1e9239cc21d0e72042239ec9710a82283a265c75f015e042414484cb057218e435e446182de118235ec0af02120a24115858b27f21d34a0685738da60e02265c5530ebe08ac11380af02120f3415a84cb0c1e190426f821d270a20d441c88c903da05bc1a0834906961d943b693210e921ad42b985410e7115ce51886bd1479137e08489711446283c10883f489970ad42c182270b1608a414381150fc511869fc834887b302bc11583d887ef14dc46943df87be0acc1ef8229003e005c15883f714e601fc2658a771bc617947b443f787be08ac11480af0cae042415884df140a2424325879125ae4adc1fb88af2d66118226fc01f002e01fc2c182270b1608a42658f471ebe09542f587d08997160c113858b045217ac84a446187be0ac411482872a9e02bc113858b091612543a6891f08c24a9484a4461815e1c8c11582291ed63d6c7b38f631ebe3c5c1778dea87ef007c1138229002e423c129807f1ec90f7e0848289004a089c114801707be25c450f821107ee0ae421e8a23141e192c2a08ee526c617743079095050e349408a8f6487ef289c3c680af02120ad448582290c720a1c05193db142619643cb954f0996137c2ee8a171cf624e21efc3df045608a4057865702120fdc1d48983043a1e5423082b50c7221ac14380a32a9e4f6c4bb84cb021203641138229020a423c3e08251106e0f82230c3df07ee0ea40848289004a089c1148017057210f44c384610c1e0a1c69281150a3f423c1298f6488c3042432589830f2a08749f343f78452089c84485830b160fdc12a85eb21e910f616380ae87ef08a405787230cce0ad431c828721ee553c23786211152211411482272112244c12a8f5f21ea10f46d890f087eb192c99e43df845608a40578657140208ac11480af0cae25b41ef89ed02120a2415c822b045202bc32b8109121203644b682110c720a1c05183f510721f0c07f807912690fd6b1c8a0887bf08ac11480af0cae27b408482b5140a0f7c4f882c78c820b1a1efc64b042215049688ee500b2222c12c87a687b31b4c18c43cb906e22d441c87c3021208a4abe89231b910e969c295ed123907262ab8555149d02be1d280af018e072422484d718150736ac28a1f042e24e2057c3a5015e2054084828904520ae436d863b1b020a1c05181cd12e2263447d878901b208641ef88390f8603fc03c892a839b02bc0848289102a0ae41d286db045218ec14380a31b02199c23781c907ee07345068929033203641e583d901fe244c3ee8e03245218821ecc815145608ac3de87c1256220dc0e383d902960d2c1b0831713ad0f2e08481cd12520364057881507ee0a2415c83a50db608a431d8287014636041e580ff0f7a4ac43f98a7a87970734494807912b9073640a80af02120a2415c83a50db636040e6890b0796042448580d913da06641fb828904520ae431d8287014603fc3de92b1115a0fd21e5c0791271073640a83f7015e042414482b9074a1b6c114863b050e028c6c0846f03923674b2388390f86073448480d901fe244c2fb808d1c061eb413841cd9b3a20c440e88390f861f6cb23881507ee0fbc08481cd033236ac9fa8543038e0234701891d0252214406c80ff00ee01d43d243a5839202bc40a85830b2208a423083cb1456283c1d282b51446190c30c8287022a23fa1d2c815141e28ac084828904520ae43278d81143e1e1c1d2851f0ae60a1a327c227216e095412991931f221a0c21e919508e645e21e5c461039202bc1e5881502120a2415c82290b06164432182870186360432788151b0229044f88a3712ea150c0e6464f844e465485b847b04a63fe408a8f90879702bc1e58461056a1a0c47144618c9e118439e452188ee3e8a230c0af0d0e0f2e11482b5050e028caa783cb14f6148439f84608797028c08487890796118439f853f1be6243a230c46126411cf640a80250452005c515864f0d0e0a1c6928a1f0f0e0e942b9464f902a042414485830b2208a415c864302360a1a0e4c0af03921cf43278a7b07562802327c73d102a360408482890c9e1cfc15c80c32c3606943fd83ab074e49f44eb47fb941a14d44fe473f8f2a20546c08109056a1b6c39f853f1252036436f895c8e7f29041d589f08c9f1cf4114864f056a118414386830d0e01641a588fc88c31e5410e810901461cfc1d5846112111cfe08484611251193e39e881502120a2415c88151b02030c327873f141a0ed493e89ba8e7f) (ReplayFast.packedGroup 6 0x14c01582b101ba28044c1891d07120e14106823501b237b453b9519129d0376070828b0aa600ac15880dd00a600141ef822b045202bc32b8109079a28144908389070a036453f951912a5038601582b10452042432580e1050e028c0e38b8311f63b942f28924838f00ac1588229050e553c0298005045602bc32b81091ce21d3438984e50da6134c1d688fb10022622070c7910212192c145802b07ae0014057860f0c824d8c070875f12ea0714a0a40e1851600ac15881090c96183c9b182850f221504299893311f500ae015800512e208ac11480af0cae27b41d689bf143e0a2c06e8a232bbe0424325860f0c821cf49b1402b81ba00141158229015e195c43a828b0f2a00ac143860f0c82071c0708986838f04241d48a0507ea27c2015c22b045202bc32b800510ea03740298109038e0ea4502864b03be21ac1e5802b1411077e1158229015e195c06389f10a820d5402c41c7845608a40578657000a014c1ef896d070a071c084822b044e046c11a909e838f00141158229015e195c08480dd130e192c43a805310d60f2c015898881bb014c00283df045608a4057865702120acc15a886b01ba21d40e3896d070a08d41aa88b7106a20c440b92b706521d6c47041c782120ea411a8355116e20d440b949113f1037615a8229015e18e4143954f08de0acc3338053000a0f7c11586570e4604240128227143e25c44f68385075a08d48518621114622ac91887f11c8a426c247909d214214dc7014053815e014c0e380dd056618e435e89dc838f014c002822b045202bc32b8a011306279450f83ad03be272a06ec053000a08ac11480af0cae03740e38a0513d2288c1d689cf03bf0dd41ec41c780a6037400283df045608a405786570212009400b864b038e27b41c281df10d610f439e84df1dca183c2ee82871a4a23720efc1090512593a0e3c79100a603741458005045608a4057865702120ac40e388f9120d071e00f8227002e01fc6f181c712120eb47aa83751205071e3c888f9021103764b8898705621e44495898911f65a744bd4053800a0f7c1158229015e195c08483cd044e21d42a9828b0f2a014c06e896d12d2261c1c5864b2582222c44b87e710761b64a1c928881c3042432580e081bb08ac11480af0cae001443a80530f2a0a2c08483a9140a192c06e80e18c1e4f9a06ec22b045202bc32b800507520eccaef89ba80a702bc31c83d700a61af44b44053845202bc31c80050456195c1eb83a90d7a276a002c22b045202bc32b81df00a600144ed896901ba27743ca80e10f2e18e414380a32b1214dc3a5871313c103864ee80af11b20b1c4ef40dd845608a4057865713b625a40cc828b02120ac4159890713d21e44a008cff200227843ab89de800b014c14583df045608a40578657021200144b681e301ba27b415882b312122814b1b826125e903760848235045608a4057865702124e1446c85c7107227c40f480d901c203743ed81c683c708ac11480af0cae25b402983df0212089c3aa864b0ca60a3450289f5056618e415a89ed050e0e94051954f107211bc3ed88e50fe642d422b89fc800b014c145855307be02bc3918109079a08ac113822904d6118484c838d058a0af40f1864b0ca20a3c1619385107207b40ba89530c720ad414390bf2a9e169c237862324d622ac00294c88587007c00b82c314460ac435b42c3844e02bc39182b30c7223c485f86e10995078e115822708c2426415e83df071e0e34084826b00a60a2c2a983cd05861ce414b8807064e07b40f18175056624e2193c807100a07b419387608e73014c14580af0212036439c860f0c8218e43af84df11f64cf449044df8562137a3afca0f0562243a39cc22702120f7c07280af0e4600941148287217e169c3708623114622ac91887f129da391411890b5216200cc24781151e951b861148287004a089c00b879e858708ac113846121320b0c16283df071e0e34084826904d6014c2a983cd004a08a400b8795270a171c41c883101b203843ed87e70dc21ce414390bf0ebe1e7e2378d25216d1d7e2d3805305160f7c057872324d623bc0e388f28e73089c057860f0c8218e414287391fa600e446c88f31cb5171e9c292b9052d132e2d3926a88c308d4084428b843a086c1088971056223ea0f1c78d0f2229fa029c1df13ca0f7c084822b045202bc32b8a0104d2260c0f1828b04d623d4391801f044e005c1428235213242fc16282c3057a014c0c38f4a80a7169c084823504c200cc11887e90fd61e7c2bc88a501c2014c32886e10c3a36ec40485c68517042411382351fa5078e05781090452028c143860f0c8218e451b8a730152192c48e82b12786287a0efc3df045608a4057865702121d7c0ef8a1f1402260c230891d056a29cc3258793271a20e441d81e301460a1c30793c283c708ac1138a530aae083c11480af0cae28040cc8109079a29dc36e889f071e42647f1828b050a078a230c1df0ebe287c4c18461146e08ac11480af0cae28041ef8109044e03e4054954f1fa60a1c146863914e60f2c9c644618456294c2ab820f045202bc32b8a01033204243208287018e247406c81e3107257b43c78a7683c702bc08483cd0456089c23081ec83bf1d7c1158229015e195c0f181970996077c32082870146031c9c288390f861e944b688fb033a)) (q (ReplayFast.packedGroup 6 0x31da0c5c21702a2150c0c5945a8bef17dc50a96508bab1a542d187310be21b1445e922d101636d2275c305031213aa2e8c5ad0d851736a6b8c550a7231a22e3cba90a7a31a22cbc7850c324ad22cac5411b9901ae701923110cd019e03580668b1706bc38f93ca8b0714fc96845818f323bfa2b1c23325fa173c0ae451381e600b2272c19b0422590226fc21b26a5134e15694f28997169c42388410fe2229472282bf05ce1c8ca8244ab8b16173c2e6806f005905d60ba94a6891f14fcb3a448d8ba21752230c3652ace52ea00cc0192ad9112e00c9550887b0064b0443f580321c5a0d6c0190359074e00c81d287e30064a2343df80324f4a1ecc0192bcd0f2e00c906e874b006437f438f803235d21c6c019290d0e2e00c86608713006490a40c1803203021c3c0190ca90d5600c874e865700649564139803204e2194c019243d00b600c802c864f00642cb42c78e5e1882162c57723f10a2e0bb828a858709548f542bd8bca1f7a147c255209d0a36094869510250a2e10a936884d707f451240538422014a134c7890e35093e1b78580846f1e24b3341cd87ae270a0e4c7130e89067610e928c832f1e54aa94135843a1a02096c095091d04260bf8d6081e31234b1640e18f2a5792062c13b0ea502be00c8289021203c2055c7831045014e3c38c728057155c37140298c92494a012c3a72ac1005e079954c800b00640128029015e00140628a370b2a162c2c185910f2e18e495095f5002e02ac267864e804b02bc01487970c724a84114828701460acc15a8017032e0094299802b2642242a015c53300520acc02980170212036410d9321005500960298017018a02bc01487970c724a8415a82b304520a1c05181970e1a06742a986670e4604241e6890f141e23cc06c821b270a20e441887c303da207407f9287072601dc03a87dd025a09a439f8620800b03140148017000a02bc08480250b2208a423493a9056a18e41598287014603840cb81c9121e04d450741c980a6005c084870b0a664c8450941978212286c48c81358f2a37ca070c029015e18e40028591018a009423493a9146e2914531844b0157005c8c6822b222a02bc3a68c830a021b4c82c82f5139500a6057800501c207349d480c301f2014c00b81b3021216540148227045204d48448fd3216a09ac134803901561ec491884ed21721dac85d4135821208dc00280e1018608a4143860f015e07349d480f900a6005c0d98595005209542768de30fae466c87a8ffd07e204d413480392a05038600b881a818b001444d80ae80a708ac11480af0cae0314484801700a60acc4f68219049e1f04504883706de54fa029c053018b001411480af032e03140704197845608a40578657140204241158229015e195c15a8a05056227b432589f1000a087c00b8591043a56bc30780c308de076c0ec920b175a2cfa00bc017045608a4057865705620ad40e4828b032e281451183a7139e001411cc0c324f9065e00280c3015e07349d48229050e183c15881090c9608e4084864b0c1e065a145c1c9000a005c06180af04520a1c320860f056a0ac407c81090ebe28ec3258197832e56b211cca1f143614cc9b141df81d648da0e6c0af0452001406182870c821644905961a8393005c15881cc832f001411582270696237c90883408057067450b8a1f0aa604241e6893902ee158a00bc02b03be285c2ab81c902120a2c06c8197079a007c00b893900fe084c03c8177283208ac1148389070e3d6a0e4c93906e6289a015c92d0516042406c802b0452072494488390f86372428980a300e208e43438286847300ac1138229047221ea0e4c28b021202bc01582290392279411a8639050e028c6e482190f761f0495b883711c21d541f041c98056065c14580af0f2e18e495081c9033a298a0e4c1c9043202bc1148639050e028c08480d9015e0f34115822727f25374a30428b83be02bc0158797000a242c31c86db2542243c48c828b23862472145c36d11ed065e1158229015e195c504822b045202bc32b81971269093e11480af021218e414380a31b91077e159802a832f00ac1158229015e195c0cb878f056627b20cbc24f045608a40578657121200ac0ef819713b5093e002822b045202bc32b834b06e25aa44f64197845608a4057865713f21b740bb85570f2e00140cb89bb0c6e27b4aad86b50f55065e109810901b200141158229015e195c1e684ab0f7e20d43ec819707c227b411081d90146078e03c80fe83bf0d7c191822b045202bc32b89090056042400f8227002e01fc03c82351e920acc1bf402b8056014e1158229015e195c4848a05045608a4057865713f22824b4f8934805702bc00280532d520d2c3cc82212c7a04241e6802b1242299c06c8555033a295c4a98177042601e4a0c402b80a602bc0028799044258f401589190e1a00140578799044258f448c85550212192cb54834b079a245449286dd0f161794728402b800a02bc02982210f3258f40ef8de3003e005c03f802b03921e2c084864b079a252c4a385e50e1a1b7491a41df83be084c4ac41df800a02bc3cc82212c7a042406c83cd14d615540ce8a5b12b205dc3f0929e838f1e4412740e18c820a1a06eceb706be0cac447405382120a2415c402b80f217943e84005845608a4057865702120f3411383df000a) (q (ReplayFast.packedGroup 6 0x222417c869503661b1418e832c80ab080c02a855102b90156101800904be080c00483ff03fe34ec0ac8d7f04aa01520acc12f08de080c00485a103fe05f472783fd108e1f3c0ac800e82fb080c0ff84fd08a61154731817d1afe05643e587ed118905f60ff817d025d1156101825f001105f624a8e5482b307fc2ad81c1006e05540ac812b02fa38b20acc1ff0252056417582f91cc50156045805487ff1954101c35904050f6e91888610ddd080e222820303fe393c12e8d46865b171c2a18535174d080e097846f065a080c27f825d07b60c0c6be43db888a35ba196c20309fe07fc731832d0612392a196c20309fe07fc73185a909e63964097846f088a34ec2008843114256643998e4a8407080c21f8e90840707fca2182031b6e0bec6de420386020c1c725416d808a05b20ffc1ff040608cc1ed815d0b624c6c21f84f10ee21df43b48563025e101c113846f007a115417386cd062218a4193832d093617b4a62855d07fe11840e18e7f099638522aece971c6a399c7548e190b4e14261c2869e88ab080c11983db02ba10fc09784071d220f6c27881ff04060df4197832d064600f4097846f07fe20fc423880b0f9e11540ad81c31cde0b2c71841ff840607fc28482e706fa0cbc6e38db28a1307fc09784072ce6370a1edc1ff0aea04bc203855d0406108ca4a83db088e173c2c8849b094a142434b92ab055a38821edc1ff025e525426d83db087e114c00494730aea101c237831f06fa0c8c752818f107e09844058d6f0bc634da284c55b0aba006c00e83dda9d211b20ffc12f03fe10fc0048575080e3a9409781ff09fe10fc00485a109e615d423783fd1086228400482610ad635ba0ffc20309fe15d409784070aba108c3b881ff0ab6111c2e7859109361294a62809508da0e8c2f68e210cce0f74187832f28890f7609784070a123abc71a8e671d5238641ee85d48a1304bc23785091e360f746be4509825e101c237958d07fa2104452861b0e5e14222c8c68325a515d60978407040608cc222815d0aea140c0a59317001e04542fc4575840608cc222815d08820184097840709b613cc0458453001204bc2ad855d1dd217e40098081038201fc07c85a107b63b8a2b5cd5b2c3235022a8c2550011055e01f81568a0b0a9c15c4461807e056c96f83fe87bb0bdc1848e308407080c21f82031c02094c2228d5687b7156c2ba8e5d0b22373a1b1c5ab05ee566a1acc407025d0d36a4a812e8407002412a8d9283ef1b142bb926c832f2ae455885351565063e2cf965882fb397472c4171843a1b74230412f825e156c0b885050e1605f43b887690e9607dc0ff963a825f14140b8817d0ee21da43a486b50e7a07dc0ff818f09fe075c2b585f50d8604ba0c7c55b19c61c6c629417d82e214140fb81ff0ab61adc97581d70296125c10b817702fa063c3e9888f258233b415981970dc105f62ad850502e21adc24b873d0ca21da41a58363103e1b820b8c5050ee207dc0ff817d1932080c35e817103b1080e3b8876903fe5334977417d8a0a1cf462a855d19c2080c5788cf502fa308c15482ad196a33cc1b48e8082fb1414672873d18aa080c5788cf50dba156c675870d0792157467085510ca605f41598cb5074e08641b2878f296a0f72101c55b19d61c342ae8ce119ca080c3bb82b505560ac46798c23196a192407283a70f260d841a68e11190a20c495b881d052e512c943417d81f20e0c1ac85050e7a31542ad8ceb0aba3384101877709b23b7c2888ec902fa119423382330b1a008c17187391c710d66282855b19d633942a894730e7e32643868359079232d415482b3184633cc3258cf5078f1b743c5943e86b31414a39873f19321cf462a8ce5078e0d641d38cf50dba1e3c3a2883107b51d162ad8ceb0e1a157467085510fce19243298cf3055a308a39fc77103fe0e821acc50519ea080c3bb834b06b20d14642473d83ee07fc92493f10d791ce61a495408e371ad43618cee8e2f54ec5e0470ba8662c4237fd40f19722d5c1b58c448dc705a4b1546e1996614d465d46db82ee529a24bc49716d51b0e10b836b23b51af6282855b0d6e33dc675853d17ad1ade3408bdd0a6a2f52340c5370a8633c2328c5050ab618ce2e68c5a8beb14142ad94f68b230c3477e45758aea379417b8db28aeb0c3417a8e468a0b14142ba85f508721642282c47108ee11e43198ea91d2214146c4463388f216442ba84350d6e19422c8c5750c6611e423885910d023a4428285f88d0316442ba863308f2195434084370a0a34aa340c43b1aad195613080088b2316442bace3f0ae918ce34085f58caa3a3476c847f1d9214146c545918b22157431985f50ca11a060048ec9086e09846a845918ab615742c884650d021af43288ed90866195235ec6810aba156c2c884650d0e3b22340c4790d021a1c35bc2851b1d1a0623b855d0ab61644232865108e210cc75446618b8e31d22c8c6610b0a16342c883ca8cc31de43b885750c1a09fc319465588fa11dc74646519dda11dc76446338c66368423c8ed88c67120c23b8d8a8aeb156c2ae92bd0aea18cc24184331b1d18ce2ba84331dd915d62ba8ea9090636222bac47d08fe36822b5c5750ad50a5606d82948b1f389c58683ab161d06361ba858f15ae0d143b1818c8c5318a431983268c9f004c95446378086) (ReplayFast.packedGroup 6 0x20f42de8caf26fe2b8a4e2d47906da26324e1c37315d926fe183830920a520262378808937b597c8b149079c5e3972306c0050c19235648394b086cf082c46a436186c22d7c1b38c4686c30d841b68b36937732ec2a18bc0920b0d149e283288683241411383409373474480b8475236526de1b7836d165126d61b7836d16f1247648e836d06e633522dece850b7a51e241ecce5196a4e4c5b645bd907a3b6c41c8177112633a467385bd17a526ce3c68cdc87bf4f141ef49b1a2c6451c23e915e935f11cc8aa49ad929e081a4d5c143040d26464c8953c93530b5c1cf49a79a6a4c9c93249a589fe0c624d1cf7f09023e1a4d0c47b22a9267e67a92f91cd232e24c8d537132126764ce899f188e0eb4648499f98ba0ecc61e499d979231745dc43ff88f20ffa37bc7830d761bda4cdc089121d2666aa482d891db23b418f44a9895230e2012c025192d18361c3860c932f085c5ab4995932a3c9c2398f2e932b120423a8fae9327026c13e4991991a2f041d88cba931f3a7c4c6c53f0a822f3a4c5c78720be15924c4c3b100a5261e85b82531f21261603492aa91cf06944734983841e0f824c0ced5088d25fe389845291cf07f413581a311cd25f6009937292f735f47c5497984ba09447a5497592ea25de12f825d1f2d25d689f82611ef9258e4b1897384be094485e497189fa13ecad2496f9f420b2c7b841ff807207fa4b6cf11046125ae12890c492cf53c44b34969846609242a8c1dd0aa1259e9dd838692cb1d8c3b7868e92c7429412a913e92c300140ec81db008a0fc24afc1ad0a5525767ca82612339256e0fc80a1065125661cc814305c9255e1d181a70eee0e7a4a9c3d3065200b41038143069125467fb8fff02ba3fea0c1c183040d253e0d68738929b0394923494b9f0609848b44949964e08d45a14947ac62251c1b0836916c5251e16c837306de2cba4a2d5d722bd24fe845825521f924e61e88206926b1d946d14933868e59a41a4492d866a0dfa495c4fb088d24a6194837e855f0abc7e9446d813a06b423644eb806213aa492c37306da2f32490c3d3064e21642ba940c923f315402c8c44923b496c5af49198b961ba248ac58f1639244e03783f0921f17442ba831e92171abc18c490985b22cc4a3a8c5486af53ac1ab8b4116ad0d5e1ab94e6920f0c041819080920b21641a244b7803a12dc07b460d8c1a0c9a481c5c5254923fe3c586fc91fb1e343c18d1491f716c42e886d690eb2c9ca108b748e9f1d3c22941d583aa150c29a8bf088ab0f44229845510e923de0b1802c91df1db447748f5a28e1bcc8dc48f38a865552478c14109d923be306885891db536c28148e78c521c82471c5db064d23762e8945c8307006c0c148d582a24efa22dc45b246d22de2038446913f206c16c41b180d2091a087c10f0bea06c2087c119021e081a44dc5c31591222642c845290fb08941bf8335040d21e60a4802c90ef17f443ac719064d21ae2a18ba490cf085c54a435f9fe63fa423b8fee86af0d5c1af8c7e90b31b9c372832690a3181c229484b8882517a0c1c0230305208e56a8aa125922c12410ca8f158e52a4564481b967231942e18c70902f15d41a94815812e03da409c7490eda203e2ed832a901348ec80d48058dd218a23fdc5d72d751fce11981dd0aea0cf431483268faf1f5c8bc47e3849a0fc419482068fc307ec0f981d68fbb56741c047d9a2860c3482247798ef2465a3ebd19108e2461a3e8c7430ba11f2e26384d88f8f04ec01647bf83f608040a447bd87ea1da23d6c7a50fdd1eae04e82068f4f0fd429447a5806e1f343db93588f3f1cd439991ee8eff528ca79477d8072596a3bcc30d20b51dde2ba82e08ee3306c65e95b71901149e29387698c0e11b23b0c7350c411d7e27d83208eaf435c85b873521a51d4eae883e087370e6c13e47518e2606c23a7c3f50169056e09581c1006e0f6c3e3815a8e8b49a433b8e5c8e7f06b422f80a0835706ac39ec1a700591ce604e846a86af0d5c1b88c868e3705fc0a4418d859e0632385c38b0ddf02bc153406980d2019410346e183f64aec905865b09891b162d493408bc70be42f146c3839e081a35ec4710ea11ade38a87488d570d3402c46a98136081a350c30d28851a7e23484670c0e14b2152c2a52221019e10383f10ca9002600480668d2f002463b4637801218da246c009091919560048e8881db0024076465180124eaa314c0092cc5186e004964c8bf3002468d45f58012538a2e8c0090d41171e0048d208b8b00246a5459180124b8a2bac0090d5515ae004946e828300240a0438980120e222b1c00918f51576004943a8ab70024473455180124bf21aac00906a9115600492828273002409c4137801204da229c0090efd081e004820687ff3eb47ce847f1e4d02d600486a90169061e021818686b300240e78e88869b2fd435b431d86e23a7a101c061275d07fea6a8d04831f06fc771417d8b8a15e20aec6930ba1056614c8286825f15fc2f540dfa6360d2202ad3af055a4c6a028d3cd0b79003e00894268013014422a8055040600240a5800f03fe35fc12a80de80ab01540ac834d28e607fc097831d2c610566101812f001209640ae412f84060024097825502b904be097846f0406114c00481ff06b2393c0c788431142211c3e7859f0ab60d3473194731c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12944b29313000a0a1c18f82d3059e0e1ca7984bf03b626442de483d95c632d47638cae852b04d414a45c3855a042a204c10b0cb610c4342867b06fe0014315863510b2279c1e5c3cb063d09d64dc8a43145106de0db9577197232c42e18b56836f33d4aa5883c8217111432d82b906fe27bc32780050862042c023807f065202bc03096430816238a085ca770cb616e40db874d021506de15c837f000a4c5c4ed8a7b04ea2162085c79d14ee16e408584310cb60ae4a35828906fe0b9c32780052b4a0c7c19982d30716176c2298327112a18240db410b8cb60ae41bf89ef0c9e0014218810b008e102403f8329015e0184b2188e387160a9c13a885911c5042e53b865b05720dfc53f8a3f021529fe53d865d84fe1292085c79d086229dc2dc865b05720dfc327800528d60c7cad2833305a60e2c22985db0f7a0c9c9da86090cba07cc0854a778862196c15c946b05120dfc173864f000a0a0453b8d7b14f60c7cad2833305a629fc3ce86290c8616dc0db4a7f8c7a29f6225838b0bb529ee4f7864f000a011498b830f065229e6057940a94ef0ae4002863f0c6221644f3831f2b4a0b4c1c585db003129d66be91b294e7479412a90d294e355140164a6d96f24d7c594465b8cb60e02531c1f906920a6493d93b08cb729b4002807d00f60474088811514c600b404d9477023a0444536807d00f60014531802d0136081c218865b06960dfc19a8115013e4ed408884c12a8a10ec22288090e9a2644ae54a6d8cb6296e08a8286929f05a40e9465b80fa01ec002811d022a196c1f881d88cb70a0432d47d78fae298232dc07d00f60014088811d0702298c01682e706fe0c8c08a82b5086210ec2228a7114da1304b0b865b08c6253cacf8a152a62081caa385990afe0cc42768a5a94db10ec03e807b000a044408e838114c600b4173837f14e61c8c53a84f314da465c8bc815d231d29d618f833101ce3bd2536c38101020b9c08a80f9288629b2539ca71087601f403d8005022204741c08a63005a0dfc30782b50696551c43482e713f7510c8bc486993222eeca9e898f10d201644fd4a71888a10ec03e807b000a044408e838114c600b4173837f0c1e045415a8431069601c42378d4d093a027422f820706620cd418f839d029629843209509177654f40708a712d362f0a538c05918b22e02537cbbb2af254f2536d1b92366400c2d58a6b838a3b8a534d02f04aa41f2533c2552339139e2738c45174a0edc62d4a658e0a1392531c137027e0c7a530cd7d2b85139e2738cbb07722f02273c3b309cd297e5628c45166248cc62a42cba2260b2c8bd4a5d9afa570cadf8fd51986113252dd4432b862eec7ea803904621fa43f6880b1142296c89382cb2379296e12a85e52136532c866418f8b56063a52bca57200e070c7e44a59977a2f3252bc1c5037e41aa52aca551372510c5144a559afa294c4f59127235a43f4ab7906c94a745dc82a917d21e23fdc46b81c10f4a1ff2528ca0b04611b2e16986ca949f49141934a4d8e861d044444a4b9afa56f2524c2272b4a29243ce8a47121e0062524c6cb0895291eb12879d0c5129166b884c2836f510c8dc91a921f206dc8334a4388fe403a22cc41d08b20c9a14ac3e100b220c495b8af118460a546704a41819e1b8251fc6412bbd042e0fd810b0c6d28f61838e4491df1dd44774a3b8af64ce2511ca2305b128e617194110bf126ae01f933e827f04fc4d5435b86b6322a50dc9ef034a50b20a6d20d029a286c2388fe894470dcc5114a37a09e0bd48874a3595b62abc57f856715f524e60a1813f12720b7a519c60308d50d3e1a78b4494630b642f28c568ff70f3c03087fb2762572450f897f8f3225fa428d4110ba1180e3018850945f17fcb1285b50f321b243a083a511112256a77889494575414b124a29a00611e48d44a2791aa59b2512c21f26691dee26084bf28d607cc100877a94470d745964a1f8af6544a50dd20d1fcd282e0208a0a943310b43e5488987a6222250bd191202e06fc83d4895912a114a50ad5312aad284e3c59652941f3aec74e4a0d963254bc5b04a0b807200f47e44a03940653ca504cd712c3e53ca503c4c50eea1dbc35983a4940b06fc3d24a03ac3e5202097c587025d2806002960f003247f426c49ff8d9a583c24e49fd874a13124fdc649178502c63dc80b08a47148c24e49f997b232dc679932f19f127de5ec85e517b50e8616783a10eda24ca4fac85907bd27ce67d8cb9076e2f6a4f8c58d2c9527be00a930093db179457a49eba5f21794ae749e993d20c1c177904093d3446c17a906093cf4c5c4ed43cb865e15d41e549099212279662881771661278e8d6944322520bd483b49e1814e510c809913293bf0b3c1cf49dd861235f24edc64f008a01fc1ef95f300bd063e183818e89cb14dc27245d585e61752486c4811219074e00281d293b3169c15f46818a821a024ebc03b162926a638c89a891fb1e2c47e46b78f321ada4acc6af12b115461198550939f175c229466f8f0a19ba07ec03501f927363c59488921b17c448647ff8f164d921f9c03d07e50fbe1f787fe93970f3ca20438f800a0e3a1c6d3c5071911465c0837308a10f2e31a800507960e1c2ed49c9931e54f24e3cc27172e0ec4608405398b630ec62a8053174916f62de954b19f61e1c67a45bdaa12) (ReplayFast.packedGroup 6 0x295a655c2f504aa426264fc255205532661778255204d325e18491308e730c2417791348bff17fc39c493992720b82649d46b243229da643c375008d26b653b921923f912d62ff84b513591de62f291bc836f06dc3bc4c8585f6097c12e8c839afa3e92640c09f072e09f2204ccaf15c62d5c65d8079081131fe1b78b1a98f732d4adc8bd698ef3a7c3c68b57195e24bc57149df8e3a277a56ac607253926d64da8cc106e62b523a8c23303ba092412381b10aa2006c00e87508a630fd42984c739c5e48ec33b4c5d83f60e72566c4cf25211bd627f874c860b2b3489e42ed8f1a394c3c686f485d70bac18282ed20790bae83182eb223d3166192839d03f612aa629ceb50c4131066208e488d53025c354459d827617e2275c6f30b3a13aa628c2d3068531366be900c989748440ec920512252f760e28bdc9887007407b813e852b1e2414a4c4185de38aa61cc48b0ac130d665d8e9f19ed2dee8b691730e6645aa4adc2012aea256a485c90b13792d362f8849896672c4c5a68b330ace2dea60dc8092ba5300e2408c029347268c7904c0b8a7e262a601c03b1bad2fd62f88dd68d731ae47aa4bf18402256a1b5c36b18992b6656c8bf108fe12048b54bf19fe611f47f74bd59d3e1c5a5e7d63116620da45b84bc38f1a3b1a5dcc34703f20d1c0f881d895eb0bcc185903a86d72d941b58cdc935f2ee457a847d135d2efe0b081cf001200b25dcd14d22d611c48ac4bad819e4e225c1c20d153d2d5610d821115150d3e1a78a22968b14f46854b43800a0f643a54b41a2962cb61308f7e962b0ab476a4b0d9bee4f5a57fc6c90d9e0c9a57ad14908ee451256dc5f501a12b668a6914909063f9a56bc00506564c4a24cc5a7093208c24e1cad706da270a56bca9506de2a8a56ac9b516b12b3689c847d22812ac613c8326937b0c64a878320922b26f48a3458f8b1e24545b283a916a91aae5de86aa955715444c24a89849a0a9a543c6d3128d2a1679082611fe12a0e6be914a95034ff49d04a7f898a03cc9d74a7b8b8a0c9a53cc859068d29de3318a7694df29bc1534a7781ea0a9a537c201257e1b9c1a34a63865201ba530c2410fe5297e03c8af094bb1a0c345901a94b30f9c0f792ee868721641a14a558b3e16948b74a4983f60a9a521c13f05c91b1e03c821326b91b06363856f0d8123de0b588f6945345841308f8094370c2489d4a15ac620da45c74a0180d24eba4f3c53d16012796325957893b704fc171434fac620da41a74945928a451a4e9c4bf09821dd4a2a49b9866e57249d884530b0a28ec38a8741285d263e80a8275145e35ea478c60308d2149425e8206912b0e9425f4875ac4a287c36688048c37186c172857f2aad21a602b8cb0907b23c4281446d977611b42f286aa8faf54f44c789908f4b55fc1f0952b1a251d5e61e83ab18e91aae52c8c950762337234dd5470e7a0e72023c04707a60dfa32dc687143e280415c40478882011a306c69b03b116f66be91c08537327c65d83a917b9042e64883af19ad017ea2195bc808f0a6c0858431008e0a041c0831119560dfc1a58071088a10ec4b2828104fe0ab415a80050d6a1b3436a86d3070e076c25290150b7a36bc25f81fb2cad011e085843105360e041888cab06fe0ad41a58047050e010c03f805f088a24d2023c2e7056a193c00286b500e216d414286390c7618ac42c805f00fe011c27881db0c1a09d4235858b13f654f4a21898f236518360ed82e706460ad42de8daf03f60e744c88d7d20aa0b2c7fb917d102207043d245bd8b7a26444f9858b2a9620f43558af12ab63392236cbbb0bca2ef214dc29b00fa0dfc0858381062211b403d860d19560a0408a82e70876111427890152b462972306c11d02220cdc4968a63040d11b614d8115050e10c414d8111023a01ec03e837f0702042c00285b508da585c3ba959f142a35344a9446d888a10ec08585b50c1e0a6c0888115023a01ec1c79509000a0e0418882e706fe01f4218834b0c1a17fc42c846d040e0e7419a86cd0da60c9c32185db08de19145378a608c1b0aac3078005022204544ad860d0692526cb21876d089600641cf88690fad18362da959f27621614526849d0c85170e88b82f520b50a6e08580050c9e27bc15c838106220a6c1bf8043011609fc4948a78853710ec222810b08620ae4002829a874335f4528948b1faa56fc6968085235a0954861429b87020dfc1d0829b05321b3436a88e287430e0418882e719560dfc14482870b6a1b340ed838b0b860a9c0fd820107420d24a4d885913fe583c2f68a548b870cdc1208a4885870b0c86b44098f0e3b1a145c9e514bd06de184955882170e04222810b06fe196c327800508620d2c204893512ca279c2e19313112a010c04583291266590c0db843b0c9e010c23780d100fe274c13f808b0146259449a800500e216e41c38a1b0d1e176c31b87810c1a0824224828b0eae15a444887c102062b9c71e8a948eaf335c5748cc719aa2d7c3ab82551cf50a2e1f08e9f10721f0c42e810310ea26e41458afa93732c241d58adc836f0c7c4b293130876010c03f89d304fe022c4b28935000a01c42dc83870d1e176c3c083270c1a140c26d8e5d08ba06dc41e8e9f19320eac67b489588760dfc49a89e7112a406c143831f059e134a44ac5b906fe24d44f3834b00e2)) (q (ReplayFast.packedGroup 6 0x125a25ac4d9000a0ae41c0837f1a360f548fe927d2b4a05ac19a823f044a12d2627c6cd07012bfe002961b02ce0fc23a4cc4517820eb46464573a162094c7c5452f861212de7db825321b1063e0c787430e8200143178aff0aa212dc02d82851a0a240c43d418f831e15cc1ba82e705520f94158828500b612dc682864105020d2c080927d2b66241c2c0852f12fe052caf48275140a352c53a470f9daa21ea2b9c18f07ca0ac4142805b096e341431786410c7a0014307837d10b215ccad986b70e9225fc38795e904ea274c62a8ac518ae313c10d969a93a706dc7128c968d6753dc53a4573800a18f431788590a5f1904ad98ceb12fe107425f84c501de4dca0c7c37f050a12dc02d86b31b7e18f4320862f0702048c15580f90ae6001442c82e711da0d241878a2d0e2614bc234808113f6510c8dc9003031e419a476d31b13011ace1bf82850502190431784b7070256c415c8573000a0d2c93e86b32b66112c1208def04ea351c63b899e8ae70e0425b800505020dfcad88573057254c43599617083a112a2b9c005050256c453b82410d66112a25bc4b70d921b4c31786410c7a00142b982b109b20e94526837c8caf274c1bf44b7800a18f431786570c8223b4158837d10b210ac26c82a907ca0f8c1e7843f00b60a141a58ceb0e9212dc407865f0e26091419a897d098e481469d8a0514623504b5e814b1a97351c671c53716d6338ca548cee9a8f2bc46798b6d19ca5a7c67a4d41a9ea3152518c4ed146216f269dc3ff05b2510c05382610bca3e8ca928c7092fb25f425a447588ea29ae13089b891db195c1c047fb996e305c4f28cb48eaf3a7c63887fb180d195e21f82850cae1d5c1f183e505520dd493e81010ea210ac4074657850238bc32b830f14591d5e3ab86b38e1e040435986cb11d91ace279830f0d6528b677a831e8eaf001422582e70c5e18f4142927d1a76140c0b58163061e040421f864100b60a04142842b0eae203c4a8c7670bb504063b281008eaf10fc39180050c1e0d2c1bf8245048200b415c8081265a03e42688d39145a25444ae875717aa32d46798c231bf62f5a516ca2d2b9e31ec4f58bd52af528b650587ed131e510c45089ad14d628b269dc43f000a13cc47695a510b254c421585da9a0b0f546824851879e0aa44284d39a15e38ea69bc551089534d651095969a0b0f3c6824c97992e54ca696c307061241c2695c5510cc9349e7b882532135322e7a682551f4931f686282531f3d2ece5d98c8b076231f264ecc9d17b60ec467d484d8d262132692c253216134861298f609a370ae453b84d89a1f2d8c5c983b71635341610282b899e317149694ceb800a18f41958748994f444c17b91828d5f1abca36480f800a18f44074b97840e0e644ed4a5386520d22407c7490ede203a517c1bf203d28b67fb900d2c3240124c7c5ad0b5616848e443ff89da2884903898f07fd288617783091ef6098489b4a0b86f6391411885a1014d274e96d82b8896f0f3c002863d0d6e1d243b6876f0e1e0cac2fc85f313b6176c01184b693a311d42de42cb859608c20fad18b223607d48bf42cb9d260b2a4dccfb91eee3e547b38a211f5926b689290fb237628848d5498f84c211fc05340df90b2037a4accd7d22f922564d682b88eaf11e423f917682171d5c08583b5074e329a3abc757188d1fee32595ac8f6717943384475a382407c23a91d88e73179494d470b8b9a31d2381c1a50a551ac610d85e500ad18362f289cc8adb53fc15742d585aa1c2a2b1cfa904a64332028cc7115962eac4e88c7900a230fa116c22d2b2d148e2f2963289db1ce438142af849206c44ac855083cf38bc0f3422f98b62e941d88c3a80b71ff402d856d190e0f4c142834b008e193c1f282a91372193c4f78071000a0a0414284410862111427f84f1045e263c48482af1af63264a24838309da0c1cae544eda0723f2c8398a2d20cd0abe2da8a2f112a1a9c4e9422f850a16d4140846f0c8206ec64c8a0a80b711042b6804705520f941f183d70c9e27bc64383d300e20a04142834b08621114276816d262e4c542b181b32042013c02e805b0dc209d426089091472325c157917880b706cc140828508de1834253805b045a339a02dc05b22fe3fdc87891750072530c3d988ca80b730dc41f8849045e232c02d90bc845f461412a90b2845b0c248f9822d045e57041fe88470f724094141909704aa4422276c56d008e0aa41f28c870502148c3208a53088a27bc02385030d621fec2764a538e1e1d22502c9f7172e2ab45ec963317ad148e222856d008e0aa44f78c870502148c50f93b113e21ac628184ed1c5e49a45024523888a15b402382a907ca0f5c4f78c87000a0a0414286b10032140c2768e2f0a4649a42a88a05ad7a017a358c4450b0e4ec423785030d625af467348118d921d04246844a8ffb0ac402343a1851235f41d08a528adb110467543a19afa56fc1d08fd5140a15b42b785a10ffa20448938db521f932ae87c9121195646a2675c37d008e0aa4a5e82e7088a017a673cd7d2b765704ae18fd52c1a1ccc0e287ed197720a41e14cab944246c264fc6d310e9282e6be95c3141644848da91b121f21684ad54907863e140c48388ec993332644f48cab193d32664f4830719310abe0208c37108e1ee415794c3016602148794a579afa) (q (ReplayFast.packedGroup 6 0x92e4c689ba845f130425f80f32b4108b674f8569179618345e641f5ac7e13620e6d2e928b9056e1988333172e09ac10340fb81f6056a0c7c1c50e6631320baccf917b20ec464d415b861204e67e1825321c903ee18480ed84c209547ac40dd83ea466a02dc2551e61009602d8ba1039a009205ad4431f3d02ae8c982611f21016e0e684a91741014e02d80ed0c7e014c07d82a911da02ac1ba83e505620f3c14280b5093a00144ff86cd06221ad493e818f0502183c1a5887b0bba10bc678815b045a11bc17389fb14ea03740e1813917622fe45cd8ab310022fda09cc513027205d2116ce2f064a3ba20bac2e708de29d44fd80dd03862ecc5fe8ab725ea2e7209cc6fb02724c7c75b415b800a115c4fe8c5d25b903ee14280ed00a6016c05a8005015627fc18886310c7e063c140879d1a0a0dfc42c815b088e4a4c07d8cf082b70dfc68285d9091a03ee0ad8348816b02ac140805b00a602d41ba890702d60c3c0b1814b01da18fc15488ed07ca0ac41eb83cf050a127493e846f05ce063c307834b19ce17749698cf101f6037623782e713f6037453a40fb873a07e462c40dda5ba115c06e81750d6203ec5698235157d05d64a484dc81bb144c06e8bb302ea06b65c985431635037609c82170db63adc06e860d191104e65aa856900ae18345be40b5831e1e7414280ed00a61274055927d0c7e016c14080b510f60dfc68292d319e204e4187949b02b7048c32b4139acca28b205ac37f263602d42234113908a20aa076c18f143e4b4c4f880ab05ce016c029800505020a144fd80ed2c1e0c4427882751afa32aa076d27d088e03b4154870e81db0dfc43d80b5800a092c76a806d053e108c19a95a5055648dc0b1816b044a03b401640ab80b6014c0c78281050a395c1be8381055202ac31f8631016903861cf8b1c816b001442c80ab07ca0f4c24e80b5267628ec46e81390976111a05ac0ab093a23b423783e507c60f4c002860f069621ec5ef842f19e208bc070814b0a06599405a8e5d28a903864c3887b0bba038416c8a7508ea38bc02886711166232437d88ff0e661b7463340e18a5e261a055cecf014f1c3c2234053831e014c26b8ecf13e20ac43ce805b05020a141a580a728ba5894188927d247202ac1bf833707a618a2053c05309ae063c15584d11d9e0ac4089812100b600141408285069610ac1c0837f24fa5424053818101564cc4167816b0d3502ae7a987d72b2d029e1e9832324fa0b9c7678a1f0f3a183c1a5892d066e0cbcad292ab040e18a41ff84f30036149c05380ab0b75029e50594430fd2029c405826112dd02ae61a89f90ff6515c15e957e80a710fc142805b00a613fc8fd84f1031e0a044e580ab08de122426480e107ca2144a2e82e7062216ec6be815b206e41a47e490550bee41920adcd7d1986056c13085a112f61134792415b93c646f40ad900881c311bc142800505020ae41c0837f189e0b9c188801904820e82055c42b13e2196ca2e83e506ea327a029c18f00b60a04142860f00a618fc3188489099202ac142927d05ce11bc0c7805b0502183c1a589cb01c20f5c1f183e505520dd411682af120e08cc0a584f301f616ec5c084dd1c5e2d54289856911164adc536860d17222d4458c8955279a208a070c28524fa18c431f846f031e016c002828106960dfc42c895b01c2565c11689331d3e54f2070c0050c6218fc1bf8859050a49f411282b9031e1e744e582e708de016c140834b04820a8414f823f065e569443e801908a61d3c0a5816b035a1c642dd8b8101c254f425a897a81c3038474f8e1711e601e457740ab88de00141c0837d055221641c083e507ae0f3c1a5822d065e0ffc05591fb0a065af426d82d9131e35f4528889f0fde17943db85bd22fe43f41419008815708cc0a584f30966249c07d84dd01562cd42dd40fb81f61ac45838af9157e2c1447e95f081f7144ca538e170db607ac03c8abd29a22bf2055c4ed09ba144c0558aa50a6a2a72055c21b0ad2223c445888d0fea232495b88ad14da02ac763826516ed02ae5109207015603ec59594d1172112ce0a58233001e4aac25982d90b7611d471784c700a217944e68c831d6e01e456445bb94d6274223acb8108ea1982259c70109da12cc71784c70b761ac451a8b0715f22afc36e88fd12991ac6109807918524f7a2ddc5131c2e1b6c03c8a348a2723f43c387911a31131e26e8b3316aa5a6c2638b1889bb2e345c58b2717121e0c6ff8a9e898f2ccc2a1969b172112ce27685bb25ba2e041c18a21096512d603c8b09160214f455944b3a40e329c2d68db1108e1ee4259807904c21df48c544b39ebe3e3c26e8e2288eb075410b87912af2385c36d864b00f22af21ffcd2b08a508b61168ce6873f30045f694a917f5014e215818f00b60a04142834b143e12d41f182a900a60dd4124839e81df03bc2894053850a0a0421584b505520f941f183cf031e016c1be84d913e2287c307834b073e4aac19b805300360194034876f11ce131c007966526e50e7e00295970f923d4c0e2822f140a11fc2b18733157230045ff8bed0d622fea117cc4b02ce076a029c4d9066e0cbc229839f0c8a12cc1ff84db09e6076cb5e82d9113e17944f0822f00a50ffe29483ff05b228c423a94430b9a029c2f28c78946318cc51843ff89da0ffc6768d472b0e) (ReplayFast.packedGroup 6 0x5af4154860f07fe0d2c16c865700a2136c96a415d82020634767805f045a0aa430784fd087610cc51488d52c620ffc5aa815c831b040402f822d0552183c28383e7041213f40aec439087610cc51488d52c620634226410182ba04047678a1f00a6017c11682a9001e4d24228415d8202014c02f8285050208b41548ecf13e2287c30783e91c5e11d446a815d0d6609d4327937288eb11047aa92ab003a50b21f4c47507fe0fa410d865688eb48040db82e308820074228d2ab1ea90406029805f050208b4154860f07ce08240f792ef02020fa42739200889b58c42268b8a87d30ffc0c6963107d1063659c89e5163d05d6222893282030a04116805307ce07bc97781f10f32017c15483cf0c1e56cc080859d068a48041a783e880bf017c28389f1045a0dd450f83e5079e014c2db88050c8505764c08f5480bf057476789f1143e0c64190813b05ce0a1411682a90c1e001427e805f0eda1d8c3b792a7041207c423a8175008a4c5c327843108820d1c3be89bd18e611420bacf5512ea09240c685810a2605d223ac61b262e1104539405f82ba3b3c19082e708ea4c5c220805e88eb0574190822d05523b3c50f82e7050a183c7aa897504924aac0c6801b09e6186c228852d03de4a9c3c0858128f2085c0bac569112222d443e8c9d138e05d4325847490fb12a429f85412cdd16066a384a9089a54d2254cb4108fe2a12228d37308a20d340a68d4682bb0c8427e822d07ce07c4104828114b218f4391832102960b9c14282a90c1e16043b6871312160d1c98d931709e6186c0ae84a9140a14dc6718b6b06e633ba254d5250a8212a20aecd47107a0574226c44d06e62a7a0aec15d08fe2d0241ecbf90a76342a226c3730899186e246825d129516062c0822c897726dc60f422d87f208b4190861b13e212ec900887d05020ae41ea80f5116616dc11289db1c5e20f225dc3f9045a0c8430782852a12251c25d482b84ba3c7230dc22d05720a041fc860f064254244a38285097621f490080f50cc6235421981f509ce38bc2ff92ee89cf49a428144bb85b20abca9584bb06a202a47e38ff51fd61a842198fe686a30b64a958948849b1504b47422d87f213f430d822d1d9e2c344a3934912ea252c5a08a8508fe139a116c2b90c7a0934002862f10b21c8c1e9861b09fa052c1fc860f2a122c344a3934909e656cc14089552402227c11682db25de112c0fc8241068d08b6712859d025e1e044ba8a85133a0714116424d849a0d4415c424d8c360fe450f8ecf001e4d241268f5486a3186c1a884fd02960fe43078723161a003c27995b3050225549008ea31056161c0fd8a8892ab542416c82af0bee0574a9580a9129308b45d44933a636238e21f95948c370ae41fc831909fa183c30d82cf11c63b3c14289331292110498b90a692932d04542894b12ea11fc4c84933923a283cae989c3138a097c9b0461b87aa0fe418c813b05ce13f446f89330f3a3b3c30d8d31050a2524220894514ea2f546a3494996822a144a5834d08fe351a499c3f911be13f431e8933050256cc18c813b05ce05ac377931728862d02499d31b17be04bc4de827314924bba496ca1b2cd5241e1398e2491eb510c89c48e386320b4c09d800502d618f4225838b04820a0437748b3aaae53640fa9236913f480c89e489b8a8214cc5f9489990ee0e8a43ec4d911a920ae751944525de27c2411c30105f60c0c831480f91ea46d20aecff51fce05747f642eb85d6545a336c78b0cd91d46624837116711ac682591650d42451a283c6b107f21e64400800500a6183c1a587510866109c21c81b707d216dc317885919d6090440743e985b20ffc3c684bb25aa223c306886d113e319459c92cb0a0e0fa23a8c6b106f91ade21c887a8d630fe43cc86b706ea014c21384390d620f8c15487508cc353e43304821a35e2aa457083a915711f5e05788e28cbf197c8f6432d865a319a32fc2611f6d0fe6029840707f117f620e865f097d0686643837e8143068405043f98fae1e74140828500a616dc1a595570c8627c440081db0bfa0f4401288112d7a10cc15783f923222ea429f8bae9023204416f45fd8fae1e7402985b70c86200418f881106fd0f462fe83d12472255c408c3d3066618a23ebc7d705711fee3fd94f68faf0e04002880100a616dc21c84270fae0dfa400c4fd00a51fee2998541174d1fd63f080d0845f130c76a822e874b0e9491b47d78c5e2164ad286cb14f9170e2e183f887e746448f0907b07e6405a3e5c2a3048d109621287ca8f6f51b471245bf838a16fa3b9c7730b0e2e8a3bec0ef09891d3e82a830d23051c661e882dc88b700b4077845a8e1f1e0c44c443d81de10f426046b18f320404407469b8e862042339c3970b3919c60e88bbe8cc333dc29d8d0c8cb72a941dc8a8a8caf2b245678aa713122b022fbc82105b1170e0e181c51f9516ee2e1830705de40fa297cb3d18f2318403c935c8a4f2c5c5598bf70d8e2f8226ec21b17ca5a6c5fe44db8c1a0b62263c07924e512ee565860d097512d625a8ac689772a9c9d38ac8896b226c54744b3968a345a254c53313ca2e62246d4431f4511d63c58672889b2c9c5b68b1714262e221ffc2d9180e2ea46388c5514262b221d0c9e518910e7e50f84d903ea03cc95542af98ae2b14622819d18a9099605d80c90059)))) (q (q (ReplayFast.packedGroup 6 0x33c40ed86a50d4e4ba4293910b146e198c4f58d39029a10cc886416d80be0a1430782d909fe0d5451581db0e821d0c15783cf055233c4228816d2c62148c0f38441068d0abe02f84ff06aa251c15743558d0a18e433d868313962372157c2d900be16d41428281000a28ac15c81db0c5e1d043a183d519e20d54225838b0aa213ec6f782ae86ab0ae41ea87430b6a00142c386a50ba2198c69c87a7055e10cc1aa42dd913e0bec254428b883a27f202fc05f0c5618d4341868705660ab41428281128e0a2c2ae4099813227f2145c00509fa16049a493170c9e01144fa82dd128a48041454581888e3b5435c455d8d6210ec21c8a288a5f54945fb452d979214cc5e345278d4e31043e8450984660774523833d10e9141e36487410e8634da26ec1cd00490d5e1ab966c86b33ec413091e483fb07f41ac44898d021982079c0f31675117e03287ca88b7182c640444d879e25fa1e8c0c3144908ae11587c6878f1e44a004119844e1f8a087c119021d0ee62ab83c683170ee40c5435983de0d62146c2f905190b5e177850885ab13240c8845a841308245fc8c010a6a2fca121c475026648020c8c41f0ef903860c68568815f02bc293818d0f1a15a40708b192d362c4a070c78d06e6183455a892f17c501461b98190803300641548051084e10c42178ed500a63d52028c24300a2101c028863f01c2014c19082e708de0b54222931714950b5649984468487014407082e708de10cc220843f00a60f442378c8512e9006602886410f3a0fe431f8631003210ac21380e108de0c64173800505720a0412188df2cd9090e1698507191e29ba057cbf909ba2ada00cc28501c20fe4190831902760144226846f080e05ac22f88df00320b9cb364019880e1904173846f088210fc2448a8312ea11b400282b9050204ec0b580af0c7e0b5c16a95450032090c47b445f8c821e7431f8631000a0f4c16782d3003214bc24e852d263633c44fa845f25b914be21f852d800a0ae428387d68a47042c0e281c31f8d0b5616b82d489673ca41309018889b03840288351819e49f21a3c82b129505e6009817885bf059c0b0802c841312cc2a185371a21079e2e18a16831f412c7f5913b037e05b65d48bab05be2e52085d045227a07047f240e180a2101c029805108de042c15480e105b21144b18966d088210fc1e840e180a604040299201089a063c099802f2692042c15482850502052c028864108de10fc0b6889f131e25d45a08a8524be071442380e10f721ccc14190ee82db183c0f3878106d225d47aa9631142a08cc0b6865a83cf4a9c104836912ea58c450a865b17262ca45c5878511f1063e029920102160aa41428281089a014431f846f0442207c16e87810eca1d8ca3692691c4a04bc4c781e7262e23b4244818f113e25d45a08a850076497c41f8309246243bc8b386bd22b5079e9078346831f183c908834704660da4b188a15154605b66ff8b2882170a14140844d0296014c028863f0c621904237860f000a251c15c816d02164d242fb966d2a120b644a3846f099210fc1a8852f0c36063c4ba410b8f3a0ae44a380050a462874b3682d9128e110421f8a8312ea17940858e9f189105b6320879d050a0a04029863f0c62480409d852302da04cc009855d0a5a324c0f38ee88a5b48043ce88590a0e14b41a38bdf0f5d157690083d50f3a10fc296877705423d52296d2010a0e3d52291c2dd10b22ee4283c2a114c10b7609d8ea30d5e0b72273cd7d22711136029847505b201441b5844d05521144b1886b088a32ce45478b370a462c7a226c053128e1ac21b5c28500a611bc220843f2c3a25d41b5963107a335f45a0436b94ae2c2a1b0c0cd00990d5689d8feb22a6457c2df915c85c3291453b42df8c9655e40c6c21716a9050e17082df02864bba028c285031a20040ed8050856f161c372940c831b063402f816900a10636190805f80a2113402f415d846607741aa405f86c2057402f89f1143e01441408285031a207c11082a90eca1d8c3b38ecf28da3894a0682491eaa429c493920503b217fc50c42af829a315c2f28a82831b017c7678285050206341b0815d055e13f44a28d1b262e0fa20c6c05100be27c40ae92011c4a068c7518361143e0014140946d28361d8c3b78877056e207c2db836b050a0a0430792010202136468d80f5262e1574104889f07a223f40c6436b80be27c40ae92011c4a0144140946d0ec6207c15c436182ba017c02884e706c20aa44a34361850227c450f860f06c2207c3b2876314461edca06436185b21bfc22883610a7e0dac18e8b3c89cf014402f89f102ba4804712828128da1d8c40f894689b714cc5c344a9860646821d0c757180a0e846234475904626fc3ec445185b20d84a6f87510dfe086c9b096b90de61d643258c0b1819017e028805f089b2004286405f82ba0144b548947050a017cb5484fd055e0ffe4a28441087e0fa6254894a80bf017c142828102ba0144b54894728c618f490092691b2a4804712812f0b0e51a427e920107aa183c002810109b211042158d1b0cc647f43f9823f06761e044be889f041206341e8c4a91a8e08b674f8cb8831b12a46a38e9f0ad2183465b415d8a1a0142080c92d060659aa02fc0512d520ae2028c05f050208b408085b7031a27c4321955702ba20041f283d11022) (ReplayFast.packedGroup 6 0x6c25585ea8d03076c00c86f48cf734b43a746798c7219863cb8b42833f07ec0cf84aa8a131ab4284906b08ee419232dd5c524bd11560028c4a82cb1154aea404d82ca01320adc15b127108f62bf857b0479189e3cb85b10e82189c33c87d114f502d615a80b48c1315ac3044657912207ac9bd464383d64df231fc79126d61ffa31dc5f104e118d66be9148815b00ec05646338c6632d410a8b6c8c6708744cb4631a36e46a423b91b28c5711f4b52461ba442040a17cc2f91c6d182e31c8052829307ec0a443a1866e092210bc2b50742085c59b8215188d14be27e8446842f085c10e8b2e88ab115441e445d8a5e549422e460993b60d22273c99509cd0e6e98f88fe84d7097c12e8fa48137026c1358609073517fe1308f9c81d30ccc07445cd8b5a472a074c0e90b9917de0028898831f063c4a541438d4e050a2e6d42312a5170e18394428a7748e429d45b585de0c247bd43478b860d1c2da45c398b621ac62a45bf9ec24b9c7ce43dd87ba4024811847d203d0f761ee91c708fe47c21eec483090247020a2c14507b914961fc891e87bb027429283dc8b6b2ebc2a08c748b03312402c8c708a9f33d43ff8ce087f31fec1fc94f685af17c416b453b93520c9a29cc1c10a9d14b68c8830720f50c96192802489bb54a45e6445d8a7634221fcc3f90a7631a222ac89b2ba910262a0853317cd0fd638b85410a5904d609a84dc82d704d40b5821315d10526100814901dd0e2e1058b82870f0f644b24295a4fe0cccb0f40b5816a09e6159838083431a24301416b826a13745af4163a1c611f463e40e391e6334205ac2e700320014159837f03420f4c071843f085e1a2433e85e70bd205ac0518279019a02f424d829502c61df43de8591066e02d214ac99b145a1174193427984fe19f434482b306fe09e405183d3000a025429c899b063e0c9c199860284f32b5c159837f07a60684173800511de16441fa8279065e02d213cc31f02d216020b5c0e3087e0064252816a816b02d4a21928482d7038c2f485e7087e0acc1bf8019000a2b5c1e982b305ce0d2c143816b0dca0ccc42c9309063e09e480d84f302d20e2c3d3834c82d719f434482e70b22115430483f509a61c8480d890f02d20d341c540e3856606841bf80e3065e21ec0028019056606841bf80e3061e0cbc16983330b720e1c17386670856176c19385ed2b2e3f04a2185632b7e231493a907881c70acc1bf81a1055a006400280e309aa22dc49a8965162a0d240fc816b019a02f4494416b80324ed4b2b828681c70acc0d082e70032001414a827f063e13cc0b4816b0ac24f243a68d77064a257c1a680e2852b0acc0d082ad00320d2c18f81690e9a0a1c1338a09167e0a542238b1510f50a5615682b3099e16d461a84092c3e32d41a682948b6b133c4cf84092a9632d45788b6d18521b7a204ce9f0811149e293917e8b030d342aed19123d2479c89585d5220114e60b493c88a4f472489390fd0baa471a290cfa70a423e72284c47d08e641d2273cfa71f3a11ec79244dd8436219a260c7190eed12a634f852a86d70dac38544898aa6155c2ac8cfc86ab515c1aa8cfa88a310cc21384c087f31fec5d443f38eca25421e5c7830e6d0e7e1f88878871726444ac436b8c6617342998c6e869b12241a68bd717f614e45f74357873a0c9439e41838492174c96e89ce812f09f44c9809703050d56a2b8c010a82345a1a3c53f0a8a2ea2153c16102b90a8e151881482eb098483040e392ba26e4057c58f00f22082053c079166d017e53390ba8033017c05382b300a613ec00c40a780be02bc27d8053055a1a1c34180a6815f017c1c0837f07a600141fc86850c6a0ab431586870cf61a0c42c80a709fa02ba053c047014d02be21383ca80bf038c31d805f0c7e101c057817505ce11bc1a340af81c618ec00c805f050a13fc93e840708de0b9c307843f099211040578a5712e9038e07182b3003213ec142805f01c60aa415980190da649f42da94d92c4a0b9c27884ff2c220a9c13a8a050912295c4ac42a781c60acc00c805f05521b4c76785b52aae53641cf893681c70d5427d828500be0a9c31a82ad0c561a1c34183550d9a160493e9509044a01c435a867b0c721a1417384f109fe0c5c07188df0ada258c4a28a5713e62c445e9954b2445038e173800501c62224390850f06ae25144c884e686af2474ae989c507e50d5615386830cf61a1c31582ad0c6a017c142832109fa0c840b1816b05ce00142c0864f262e10c44fa877d11be11a47858356854f017c142828100321b4c30784ff0f3a49f418b8509054d0d1eb368d7d055f097c8da42a78572346c53b81e7015d0736514825d04be3eca0c7c25d04be3ef202fc05f0c8218ec00c933b039a0aa4a2e9569056e28ec12484ff1932017c31d801909fe0734142864103b60aa4a2e9569056e0d3c203860f06d6063a0e6c05f0c76190414282810032251cab48407039a076c26e91392216510a0e6c4ff003105b615387bf0ddd017e02f85b5050200140b681cd079e0acc515862f0e821d0c1f38cf103e2141c3648a79028624dc88641cd80be05b427f82850502251c15786392ad207340ed802522150abe4a3805f02da13fc2da82850502001451582b90c5e1d043a183d519e20abc225838b0aa229340a18c98855f1d0c3a082b907aa)) (q (ReplayFast.packedGroup 6 0xd16250834c868700cc01e8f3c8677086c9b684aa866742042208f45087e0984843406b8a2211dc035432588f6269a170c2b3008d06860d08e2085a712c4a8342b79fd60704825429ba26616f213bc36b0ab907560ea8e4284af150c4f3420f8be21cd4707420b892e14fc26d41ffa63638841a141ed83da0d6c5c941ed86e60d745a341df8e620d8a0e9c1d303ba366c08d811504a6354a0e9c1df0cce13fc14284fd1aba34746f882e71c8a1fac4528d3f1e2639e40e990791e19077e0ee823307a60f3c222837f0d71074ea938f0c8357019c00c41a796f6450c89e872f228105be07c801882b7033c252411d8c7a56cc002837f084e13f41c095a50d96204c1f9844a82230ad4088843900a5044603382b52526238a084cd21211502867aa80678ffa019a04fc57502b502761778d7c80fb00e4a7d4067888a047c04e8067214d01eea24847480cf027c08a807b023a567c08882ab2762175c2c385850af652f415894bf044e027403e80a1050e0424482806703a605bc88586ad149a0c920b7c60f042d0426113813f021229c44ed40a18876047c08e8115055652f403e93b10bae01ec1c6954705ce027c08882b1297e02740b7810901423c2c24e802911e9027e08e82ab276252f4a5f811100f601f493d82070676027c0b7c9a5062d027e08f811d022a0aaca5e822700fa0444a5f807b276249ec1038329013e09dc040833b0502567c76a84c50562027422280f90876202424f806703a6095c7f2913f221607fa084c227027e0cec3d5802c81cf06ac97740e381c6578a04ec2b1022a0474088807b00fa251c00281090466069c04e81df06e6039c4da82ab183e4d7c4038cc902ee07b40b78bcc83db082c6ee41df823e0ad4507809d16c604440848233000a251c46f834b05560adc59093b10af60a2c4da935f256e22bc3ff409d80fa01ec08e8115000a251c1b7836d013a2c6c0b7c3f128ed039e088807b0212047cacf9613098902761b7836d00fa01ec088811d069636a446f82b5141e251c0028109034e2dfc2ab87930792047c9c68831013a00b4194838d10de1b643738b8527621c343f3864916f210c4a35409d856a283c03e807b0222047408a8109034e4e3441c882f10620ea4107819906de0db46d4800516fe155c3c983830792047c04e8b8501ce05bc0f681df0532585404f877b165203944da41df8e7e574c46c891c813b20742ab83c911be1c3494393bd0576099c04e8bf108920fdc48e409d91be36a41a58207068a027436c822f0fce19244da41a7800a251c46f8da904f60b3c0ef802d026e05040d3871a83bf251caa388de821300144a388df069601ec03e8109005a551c0ef827b84f60db41b98c9484f72d4c1b78b4883bf01f41a588df128e042403d8005005a077c15a8a0f023e0f2413d837306de59c45ad870707720dbc1b986450c92192c4da8b2109860b5423182e084f7237c4a3807d0696042403d8005005a551c0ef8115023a09ec4a786aa84f711144b941df800a251c46f834b03be16342bf8c5083bf251ca9888df088a077c22586e704f5077e0ef8a5a84f710c42ed41df80fa0d2c46f8947021201ec0169531022a047c222809f03be0a0413d829b08520b4c2ed8a4e85a7180442c42b785a60ada14dc49f1835096e3b687650aa20e82082c76506661302014c25b020a0ea40148b56820b2d2c014c105053600a400c429b8caa0a6c12d83a904ae1b4c1b84105820a095a1b8c3710caa1d3414d4371a5f232341b8825b0416195414d860f0c72573c1d38c110c9627ac45d43a78556006212dcbdb17822c4418e8bd684af1d2412b8bb7074e2e9212bc3a9076630ea082c6552bbe0a6a014d5d30caa0a6c31c89eb16ae2f0464683ad188a54c497c95cf0f16183c63d8105005232bcb0b840f092232c2082cbc118f6183415a8ae30f1a08441568c1701b2133c6578653020a07142b2888b11224adc3e088e1020e095c12d8868820b036408287c111224b52306d5cf18f6195414d86b10d6a2d5cae98eb70c1a183c3a646b193d631ec5ab95d30bd5195632a9539178119561db8d1e8a370e4440188e080cf019c32a81f9295502ce04187f90f6a2294a6080b307620afa0cfc6b10a361a941a0850d033e26c42208b4108fa063a358c51b0d4a0d0428686b1088226c2358c3410d4a3e1c0cf826122dd146e3528341033e1ac48b7851b0d6609847c346b3a2de022c12a90ac8d63067c352850d0d62452c8a3844116591ac635287230a361ac413f804104c2383c2f890eb08823d72358c6a5033e0d0452a86af227e13fc8279659108e1fc451e451b8a361abe1a0874c8d5b0bac178caf505e2414a352c6852d52251a343d38325ad1a16aef83418032030c1a081da83a7087c03e807b03a50d0600c80c3043e0d0403d896086830064061821f0c7214340cf80530c5e18f415586850e861d04908902109260d044b48f548d0b006406180f90c7214340cf80532d52190431781b324fa586c905898f128e05345a08eb11509143627e850d0d09085e4a382168d0b13ec3a646818f2e1a3a2f5d3951d6d12ae082893d02d5067e25582850e9a13fc33c84ab018603243a685b101762f7c2f5931b088a5a240cf81d703e60884282c27f0a0912ae25585af8b5e16c43a644ab8cf2076c902921102ce0584340844515fe) (q (ReplayFast.packedGroup 6 0x568c01e82310fd622943f688a10fde1f341c18385013e0c44a6d86372b821a440fb8131249e46fa04fd12704aa426a038c7fd0876006402f804706ea0aa4a5e844505ce110452582e72cba0954a2190c480bf011c1588441008e111421d801907ca027c948843128d6193c4f7804507c600141a5807106fa055c0518043011617441c6877d01de0ca407987752a020d24520810508de55cc72e85030d6a017c09381d50289017e07f805f031a0e2c5598b172d3e2fa207fc2d9041214b202fc5e50f161bec46787d50f86017c5c09223032a064c196815103d603fc557405f80be16f4183908282af0df42208047087600641f2809f086251ac32783e3094a055c9e8828729e62824a51829506620eca0abc04708820f943278431087600642528157088a01140ed834d02ee08bc53941778876006422084a51ae20a1a0abd3f92a0212fc22685f4828b05146898d1517ee2e241b38d08828b06342898565111e22343e988c9256205145be8beb0316341a0a2d3ad171e4fdc5c8412798e231ac6328bab18122b2c63c8b3902ee0f340bd409f808e0f941f183950ba207ec0a2809f0876006422284410d1e07e40458045069601c41be834927f2568c2dd8126828b0e540228775008e0f8c2e881fb03f2022c21d80190c9e27bc1f2837d0692051442587452aba140c1b18608828b348c0a294a32892140a093c2d911fa29ccae595bd14d2070c0ab89ab024e04ac9f0881b096a5a7c6314089811210f2195c089065518de0448a428c53022447d41a181120682313c0890d51182604486088c3b0224313409f8112027a306c0891309060e0448182812f022404b460381122b6a300c08919e10dc604483708bf7022434d43b381120eca2fcc089155517d60448a32827f022409f45df8112180a087c089021d06c604481b080d30224034411981120462004c0890011174604486368b93022432845c7811218a22e2c0890bf116ce04485f48b3302242e845918112171a2b5c0890b89156e0448590828302240a0438981120e22260c0890ab504de044813688a7022422942078112081a25ec019050d0e560228394872f0cdc14c809a872b110421d801900e2076c252901503ce2ab45ed8bd117862f5a022c089008e0f941f18441069601c42188045072e0e5415884c1262a10ec27f80b503fa068c00c9389202a1b840798909192e0aa41a243978882019c18a843b0032111432782e70a4a05a41cb93c908de292a1cbc74d094a4054ae58a7312221e7c5ee439580ce4d221bcc54304224a049598bb486a70ba41809040868b022451c802318850a760449449266e027a114ced52b42585a082c64f2ab900be044830f02760414114859d06a60cc4354828104fe0de414e85df025e38847128397072a240c22987470712081c5ef85c90b3216cc25380ef097a12e4017830f0b3a0d4c197812f1c4a17ec80d8e57068a15ac2b1925f107e48c412990e7104e43421a2d01b03b213cca51834518be0c2453a45fb83b213cca5183451e56094c7ed45df811219f4339859086f30c3c72b868907ca04bc48382b886a70c3c1a983e506f116761f18380853b0224139829d0b3915ae09d8105000a0d4c19880190bbe0a1c9eb8049019e15ac07784d91f6d177e0448e21072e0e5422982070b9212e47db435386a6031433e812e88b3569ca6541bb847a06ea1d2c4590749175e26484a4878b0c1c01e83c48b470bbc933457f8c56475423891e68aeb1964a358a7e82eb416c0ba84411e7105d60ba843f20b507fe15a81ff11bd0f56044804b092a2b6a1e7c28702360ae20eec00504fe03341ab4089a9ca02220e9c053056a0062044c1d30112077411995211ea9074e1e780471a3a022621f95210112077411983d5079e074c15c8205888a1ae20e9c4450409022605181d3011115767038a00851f0a3c81445518f26260a292c0610a47019c98a4507ab7e40b422282531e75136e5858079154d130602383e30d2d0a3621f8e8e801b1cc42d18695070a17c417c8463101a228c45e87f90c3a1afc31d85df001a0a32258c47b24c912ae05a84d8894322940fb449f8e5e464224ec49d038607047fe449d945e467224bc037006200fc7924491894a128c264948083ef1cc42d181f688cb27b4579407f80ce01fa15fc7310b4617c415f88a308c748b440586951b6905f61f6817c887b0cd40d844299daa4ebc22343f78c960a5a1f9c78b0ce90cae193832b0c521d2a1e9c8a124350f26219901885af169c16b40e781ce11cc23b91e508664702166c30b02521a5416640e781ce46b423e91d881cf10cc8e940c5818a205a00fc00501cd004600f8010844f089c28341fd83f607f2058c641016104163ba810480cb0194afc43c786961a920b5c13502d50e2e108838a8547019415143b983a2074c36143b38eea23c21d4c21b078d0e9e94487a4874311bc4e2438d808610f21b8c0490ce1064617389d2802300440c8436385662142065c1f3019603ba1aed2d50cae51d204cc46b0132119208ec9792b69042e291810b1fde06fc82640b18032044431c80b100a6006415883810da60472058c35d06c6006415895d3050a019c07c8975150a2d042d683fd108e02c40c7436380320ac4ae982850682019c27e843309de13ec6df923f064211d4292435d822200621adc5fb0cc9) (ReplayFast.packedGroup 6 0x2ab4588807904264eb43e988351a860e52039cbdb17b22f4c0398aad2d3e2c42039cbd907b62f6c5e986dd13ee23fc468883b07660f6c0398b1087b72c441b98bda87670ac45e0439585662f021c8c61b25a90e36142874c85bf4aec34f400983a2073c004800501760b7a1b1c67f08a50d26aa586fc865b00ccac7425787b61ec46fa4197832e095c581853716110c2e2bf863085a71e3403c83730c8651d2162d25713b10ade1888e56851b0adc8af41e5a2c6065612e8fb483270e040cf417b81b20cea0b0c7410e8618743004131825604c2001c0032469029600187e680bf142418380a4800f16c42cc83268007001c2178003000e10fc75940078006001c0c98ebe800f0584003817b04c23a82003c161000e0654773832d1b96017c1c84195800e13fc0c98f011bb206542788ef6832b058401a81952c0a1ea44218db1186611bc2388f0f05a63b4a0c9c26102c3001c0b081e5032613fc6978db1107e2184b0284f11ab10796001843108823aca0c9cd55000635246af819508de0c2c23882d31a9d0586001800702c213ec747842d1d0d058600384fb1a89017e9ad88e88007000c0f2816100be11046ac405f800605ec0f28e9500be064a0f2c4f1000d05860038391000705ec00180070692581443187a300063a3c146844103c9000e001883f10922184b0282c4800715542ab816109c61384001856f0805058643187a302c20b1670682c503260cb4697416190c61e8c0c9816106c6355421f8d6486c70584162c441088a3b9a0cac363032a13442444195832a0b1420a8363071a006420b42c5882a154c00c8395082e2f5a0cac195058a12041d985570aa633921d9c195058a120430783fb0766128a20bc32d032a377c0e08f04882b0cb40ed43b38aaa155c2a9848919ca115c6814395858a0654240847f1e090d8e1b1832d1b950d8e0038363072313c476e4363858a5814432888107f606542aa855306c61524770434989fe3702162c349032a155c2a982c517d2122426484d119ca02a457d42c5858a076a1c6c5590aa613245f04349800e13ec74742c5800e0b142808e8e858b0d24162838d088635121c6c2c5000e1a2c1298df906cf173c9524349858a3a841a482611a890d2675082550a4a37e2196c4ff000d0b16280800683cb38340c98d64832b001c0ca84ff1ae506560038195107e2184b0284f11b2106560bd8c371b0d05ee27d800682c30d246f44007800e10cc162400782c20e440f2800702f600d41c6819507660d9c1968ed708e20e52196c2c503ca001c2aa8553187206cc73e87330612152c1968e44876705ec0038ddb1ce50e5600385a924be210c44181e50aaa154c1b385470e6639f20cac17b02c200d40038195082a0e5421582c4872b07940038eb906ce3b0a0cac1e5000e374c1b38dde82f70e44162819503ca001c2aa85531b0e3a9c74d872f02f63a2c1ca87e910fe152c0d98c39118a37021cac849058a05840c9842b1d0d05861628161076505ee23b93ce82c30e541c88005058a079420b8f051abe10f46e9804102f63b3404a8c39039e07440b08388887b0b14003803f085a3ae471984431e01105e16281e5000e01041b384411ad10e56003819503ca367c6cb847d19be0e3401f960a87230e5420b819507220b1220bc11b05890e561628195072a105a1b3c5a906cd0e5601a83950589105e08d8d86882b064c93786c4872b046c1c6c0070b5206540f28d9f1b2e0d9e23e865b2c0d0c2e6af847d1ad105ee0bd884f24390b1600381e51dd63b841628e8f08fa581c44188431b610b16003843908763b9c2aa85571aaa13bc2138edd109a3aca0cac195000e079477583951dba3b84397838d1d1e0d9c162830b1cd50b1639784830aa614e444188a7110a2304162922a87770704462830d0f590e56770848319bd06560f2819508663a9c21f83951e1d0656219843f000e15642ab83bb1d4200ec21581951d7e20fc4208849114a10542b891f91e010eee1ca8261076711046a243958856001c01d81e5072a38cc7614395807612040ca883f108621244418e0d2c0e3ae21c8c11f1a510e362aa85531bc211fcae3436789ee372a1b1cd8d1dc211fc7474349a4de38320f2c1e500310cb63f8888683cb0a1430780070562079414080f91b1a386c73580830b560c2477181c51dc1079615a875d0ab207942a984d11a022dd473a8cbc80bf212441f8c36800f001c78c805f035635b202fc05f04c23c520cac5a50da1064e2ac855713a905ee239844e800f001c78a805f887e3bba003c2611ada3bbc00384431e29001e6b680071b4a05ec756848127ba391412f82e700be39820c5c8451b61001e0038ead02f710dc7774007800e11f478440079dde10b4762827f1d0638a42f880410b4e15642ab925f1afa383c41f83af245a212431d8007082d05de268801882af0ac4061927d128d054e4de8024828b11f41634131807a054c1184127885e15d410240ff8f0a2272079d3f90bb60caa077c1990721027e7ec848121ad01c6853825104be4352022c445008e11041f1805f06ea1ff432784310876006415494bd00e21744022846f2aba29042bf95bc808b1ff402383e300e217440fd827f00be0dd415494bd088a10ec00c95a305ce01141eb8d7d2b86141c01e82310fda20a449f809f0776070cadd409f85ce))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1d3412d800a14ea08bc00506ad02fe2c3828a816f14fc9ab406d96da05bc036947904222d5c5b9818500e501b60b78b7304222d5c05f806d07562d2c1398b23016e18cc5b683f116de016496883a902ae2a5a05fc0b704222d5c9908b6c816f05bc5b980bf0e6a02da05fc06d04222d5c5b6816f16e60fc45b78117152e02dc1d580bf1696028c13981c71645045e1088b5716da0724abb406d80da08445ab8b6d2aee02fe0b78b7304222d5c1da927d166102de1088b572aee2db2036c21116ae2db41f88b6f02de2dcc3c28941014601b430880c3152e02dc05f93851be637149e3883910622c8c105872703d2035c06a87c3103a29dc6988103054e2d2c03b81750726527c096826e817f028c036816f16e60fc406180b7017608445ab83b507562cc45a581a31c5e4bcc1ce846b059e225205bca9704222db40b78b7307e22dbc5b38117289e1cd4b5b406d814608443198b5716da0fc45b7806d16ce192496295af03922a5a036c0a316da0fc45b7806d1646071c0618a9680db03d43318a770446087c05f80b7023601b4b0b422394ee0a9c1428223166209a4108863316ae2db40b78b7316d6082c382805913160d2c35a832084d329dc04583f1152e08445ab816f16e62dbc6988b4b075609a47cc8421106d088e1088b5716da05bc5b983b52aed08461588b6d152e0fc45b782a912622c8a0e4c16f16e60ed41d583b716622d2c039816907a105be0b78b5707e22dbc5b881c90d6a18cc61841c98e9a07240b78b5707e22dbcae9819f00e6154441b88b516e2183c3d941c9872a182a0b7c3f116de05bc2f28b7082df2dc45b486dd07e22dbc1548b230f1605bc46688b50e7105be1f88b6f02de0d2c47f416f87e22dbc0b78b710bca1ad45b682232bf62a5a0b7c3f104462a5c3cc96a900e62db41088b6f0f2205bc0e48b6b19fe50041548b2287e30acc5b68b5716e2574c74c43eb887207321edc9670d010ece2c285df0a610e8674f8c44872b10cc1ca41e783b6079a1cac019050a019c6df84fd2956079a07fc61901fd041608a810486d70c0417d817486cf14ac29481f924a10d66012833584e60a1a199c67d000d0bfe9d186191399079e0f3807285fb120c03942e9808a258a168c4ff02e90a3e0ba8301221508f611e931a83af25e412e834b12ea075c2e78005051e16c4168830105d205d47b786a70926484c19e83270e3a156c1b342d1a8863e2a147c25d069625d40eb8f8b1f360c0ca2141d7886a3e420d2c1db1e3a01ca0afc2a904fa12f209fc2ff05fa0cca096c1292731045e5ab8b6f152e52dc5b3410d95b24af44d740e98f1e1e2468c408f822a1742037c0e723e10036086843b072a012c08b800501d2043427d8427001a13f4047806f07e2075c110837f0702057c132400d81d2043427d84fd0fba08841f287290a1a0aa4006411781860432006c18306ea0cbc00640e989f610cc21d81a509fa0404086843901d213bc08b86af06d5045e83d915f23c23ec48f284eb23d1043608684fd087613ec168410d822e04540864117809635dc142812d000a10e427d84ef09fa577c4af843b08660d34147410d884e10cc025843909f614bc08b810d000a0c8418f813f01820ac405c87dd14c60dfa168c433036e13bc074843308720fe4142828f851e0b42006c427087210cc29780e92d7a0b342138439086614bc00680e92d7a14341b5818e801b03a42778433000a109c205804b087214bc0478a070b3a012c297835906fa0cd40068e570c05003695e96bd04fe0a14286836b00190d66025852f011e00141ac96891226075a1acc52f2d7a0b361fc8358811f043404787f4801b5af4166907b232247948f49101001a44aa1a3c3e50f390b368ca912f220a41fc8f782cd23a903a627e84390096109c142827f000a38bc1d0810d022e030c05c82b109f61d341a3838112521f741bf80e9063d0d1e23a8321068e00944ae43a1800a012c1d083b31aee13bc4af43b3874213bc38143a1800a10cc2138095025a1b843f08433084e13bc20584e913fa12a2147d19123c247a4349828e872b13f4b4442d1a3e20b061308fbe85430c1c1848332851f486c46187f1259e231479f4283807a0c1ca8f414d9e7a098483e403785060532018c03700623c8a141c029074254f212bd1910e62479a0afcdf705a2057a107c49f2329069627e8320830706c40d2818283833f2c833848120fd066601b81c104ad042e1078fc70506414400c904b09ae066479b904d0216076c039847f208e098421a904e8507066479b820f1f8e413424182a12096411c6be826104a611d482790290d160d9a0ccc20f1f8e00e4826904b035610dc2168443051e41448238ad92b4641248278db104660fac2e0883f108e210c4208d7d245a1ee444188a5072a40d492e82830f42275c28a8d7929f619a438481990582146a1cac20f15b2414482690450216076c39a854d00e6143c248420fa09a0a84823828520a211f413f9045206a010410742a18866412a08cc2a12b9101b62ec806d023108168f3873123d1080e3ca8787136504c61a582050d120d2c1ca881f11be173c156868b04060b9c33e8683000a06cc2f48439124205a41d984f102b6574c0f28317067a177c3158fab0a12169c8d8818902610ece1a58320872b0acc4a3407397b62f4c1ed8073056a) (ReplayFast.packedGroup 6 0x14600384fb088a13fc25286d306c2056c051849b012a11242788055000a11bc2d886b50bba19849528bdf2636172c059941725b20aa422687010ed209a416a814903e6049415d83e706960304028898701be1bec46787c3105e038404c81c3075a234c650409995662e6c04c8b1681c31bec467889301c101460ba805101bf037c09383ad156e2e74b198bfc824f3054654963315bd037e65283ad17f101461a586fb119e224c3ea87c301c201441c583ad169e304c0a98adc80a32acc0288b1681830b6437d88cf118e224c3ea882f103a030406f8127028603863c680e082872cdc0288ac8824f049c1c581c32bb6234c634412789b611847cf40df92f603bc26d40c1987e30f4afe8ac081670e0415c83df028605b202ac007018e001c21c843f0022129200cc97b1afa3492003c439000e10fc06085b100aa02cc00c844526364cec173816304ad01560038439087e1a0c80a82b300aa02ec2788007085e10e421f867d09fe1f84262830b0dc21a7a02ac0a30bce03040598005088a10fc2d88d7704fe048402a95050d720dfc4ef898710421aac05783912a79030600280c10c3a0f64a2640c1800a001c21c843f0b6203043cc8161254a2f7c80a85cb0616113404a85f4818302cc0028007085e10e421f81611c42405415c946b253a0c2a05fcf9f0312419a059c2b100220ad40038445085e10e421f85b126362f7c7108de31bce405494e80b306fe0e040c0831101be05fc06040b38afe0ad46f185b11362251c0ff91b70626078204cc21302a5001e21f842f016651ac01b8445087216c435a85dd000a049c0e98007254a2f7c710812f0b9602fc2fe8de7013207ec15c844d26760b9c371825700da0d542f581e314be3e7a093c43f016611142d8834b024e4c6cac940b3887e11142d880b3000a06540cd85a509fe0d0c92f8841114a564c2e7931b0242199c2f6861e833702cc21f8445087209747cf4195816610fc01b8445032902ce21f8037088a10e40e981cb033602cc8a985ef228e00d42d2925f10822294266861f2cda1c8c33382e72675072e21f80370872001427f8007039607840f1838107ca10fc01b8005000e16c427f8439039607840f1838107c64a945ef856b0c521c546be85bb056e0aa414e41e385ce35f20f0d067235246cc1419178800f13fc222843f0cce19f434485e7000e17b41a181e105ce12620f0c67d0d1218a49fc84c083a710e421f91b709fe41fc6d888470fe228f48ca40b3887210fc8a38035247643ac2d28401108202cc7f584cb253902ce059913a8397388427f929d03cd066e21f8f80833309fc7ae412b825606620bbc37525ed053e2a0946481731c143c4821503360edc29e81e12d22053c05c81ca82a703640f1414f83c255ac2888e1e82431a24199411198fe2c3a087c28d00e5030e3cc8221018503c6203962281d71ad435740c3855250c205cc14f24c20c92058c6490f22514a050c29900e1014e2c682db04f900de00880188053125400640258b4e47da008c11100a6028400884d700ce0444b0988b68023004415a8025050213c40148a1f13e25894515961105560ac43ce85c70dd203ac955833f003a00dc06189df021d00de15a8029002204440298a2b2c4a13c4b08806724fa0d340c7402980a600440888067044e3d52012c011056a0094088806704e6001422384f10bf628acb1282e72c220d3412b402580ce10cc00882ab00a604444958ed51ea9004603380290866088c03382b5005210cc2db82810022287c2fb8053022227c44ba827300a6019c158811102a600944b88f548053014c08882b50022287c01482ab04920282014c0eb05560ac400882b50f3a02c415a8011143e044403380532556006c6bd835b056202e44f8860f12ea0a14090860d0052480418c821680530cf422988e7073200a401b818e81d7044402980a08173044403380530162111c2118f548163014c008806702223d540bb811100ce0ad411780f12c26111a008c0b909a2001407580bf089656cc0089617055602c41588229084e014c033828502462514b2188de817318bc05882b10c7a014c088806703a60014142827508d234e400984ef088e251405c88de84eb074c03382851b7e014c05882b106824dbc13a840d04ee13f4af04277928e090c1fc915e83a70ac41a09509056a183c0e982ab141e24749608891116a27943d984ba83a710cc14280530162044403383e880a7074c21381d308660444033852f00a60ac43ee887a80a70ad4029427381860e3a134c3a513f9095ea2191b2827f04fc17540ff841a02a407f405389f6014a111c2851b7d07866ce81e12741087626484c2841f003422340b9ac2627d453c80b90245037e71080de83231dfc6b8411385b2557c16c8cad19b901ae1079196802f1cac06184fd09fe13cc15980530b9a1d341eb81d1286a00140e780bb07120dc413282a7019e05a40d9804906fa0ca400b869f095212ac297812f04fe01ac10e8113070638940c882768227261c63e83bf0afe044c1fe421d84ae1e7c4c3406ba20e47bc8f1919723d2475c39a806a818b0cbc06242118e620f0a105c21d04362bb20fec2f3057d07262c689190bbd071e27e831e83471e2c39c408983f2022209fc13f05e102fe2bd80be81d31e4c074418580820cb2008c01d002105be02481fc82af)) (q (ReplayFast.packedGroup 6 0x10a4042409f8022020c0338001252a094c04f40fd8b22003a07cc3fb258616942cf800723d502e6041806907f6019c17380851daa111c003855d275e06dc10f800e810b0e04aca408382360ac400880b90866395c4a38ad909a202e41588947087e395c26b811b002210cc08f82b501f2062404185e5045a33d2041cff122963e1452a80fd010a020c8ab923b21d90586036807302c205441d0416180da058462a418999e63a7c65b4181806e1d320bfc8eb08023c8205cc0b90022577a05cc2ab017105b6a918cdc817302e411c816d02fe0ac474f87912a1206042b2888f1122232445a8189032a307c325848f09ae32e20cac5e506921d6c1f9418999ba068c610417f817208e4158818902fe060626b824a82ff08e405c816d05620624a8487910866047c2b28891116a06544928373097633740bf818104f5065659081a316c506261b7836d1a1e06b499041818c96123c1c187910aca3b444458259256e21cc1fb935f052607a413388e51c5e4e7c26b8cb282ff4a0444688ad2562150c1d8898906f21c1c2c9841325da185405184971c3905b626880b9056a08e41588a0f02da05fc11c80b905620ad4507816d0302336475b888b256e32fc01b8c1d26ee099c1e74181a65e0c745fe417f99b60c7468c416d856a283205cc2b1017208e40b6878502fe2f2466a85e509a2135c65e8cb50c9212b430c8545199a19b445788b1256e22b4b498c910b1634c43b8417f847202e40b6891d2a1255fc41b88b502fe56b430c84d109ae153a0bfd509123a55fc325817f055630ba0bfc91d057905b648e8bfb19ae345c15e855081730ad466982b517120db415a80f9171208e45fb8d151df620e44178833115a1f6c05c8d0910624adc26884d71a0233cc0b68ca31a6238bc6368c2c82db151477d8833115a20e43ed83b70dd608dc23d82ab056a01645c48c2d1a02345410a94132841058e036816182a201ca0a9c0e71e0505263cf820480d301a427e8000822b129c5014069800210ec03440818b4e08c2034c00107d60d0c0348001022a053443d829905120aac0a18037028e17c42d3887b010205247db815304621fa491680ab04da0e141c18f73065e358a0a9c3071f21052601b814704c205241839192829309842f885a704621fa43f7922d0f9a09bc05591e5001654520a3d39d23d5020646287eb114a1fbc3e687e9245a0c342f892cd04de12cc0058081009602ac936846f24c603420a1d10304c23d9205fcf3d04a640ba034c00100c202fc35b961500d2001c495406987d6096cb0a814307c60f9407080890c4e0acc0a480690c1a081c2fc82b12b42161415192170e3e051c25f414983f6026c15286052c3e11440a3c4071ae1050e3ee83ea80a7014c55882e282674d0c89d41259f6e09748b240bf80c2000421c80be822b10e400040e1865e0f8c1f2856c817f21ec76a8037050e22dc006407f80fe01c2030c43b000300048da826104be3e7c0229146800311147cf8037236e001c8dc800121f245e496787e91016097463e9147053234cc97b825b00360c8c197912105920e0c13e941d0ab63882000c001006e46da000c0e100c202fc7cf9179024a0454099914705f600040a991b8800317c42d38731028648b41388001010208c43f687eb105222941e0926d036611bc9e441438e62209445183c124da06cc2378104826702fc7cf8125022a45e4030801726920c3c18a91210baa46e205fc147006601842f885a722f202fc173830f062a08c489091b908c61fa205fc0610286018405f900322f2005c02480330be222fc18487e908c604cc89040bf80660384a60922d0fd209848da8007237222fc8bc406180c23e7c05f814784ba451a05fd067017e46d403082611f3d02fe1a580e10be2169c2ee800723720c3446287e90fda1fac9168829114a09b48bc873120f20f141de864b03720c6a030c04520ce00f407085f10b4e451c18082310fd248b4a608271200602040a980050086419c01e9147060208c43f4880b237202fc17c91b12242051c016806112d503862d38383029205840708163017e46c41909268817f46e483388c50fda22848a38303017d058e0939003009203848a3825d04a23e7c862807f80c201fa070c149024e400c070813b061e02ca070c161237205241c19067118a058c3f4880b01c256f42228c7c82c723143f688a129b646c43fb917882c305241c180070d4e054c8a383110be656f20a9c007055d0526890838522f1050e27f91b8824f028c092c60f2449048637686f10de6000a05fd2e5037a02fc222880e81c30c8c19785e32241037e9c0885b269903060c282308167005c9eb409985520f8c2e440558b4e25b200cc0db0c924abc9d24007887e13ec00c8007006e197200cc43f000a00642c3858d024204ba00cc0370031014606d833a803301442d886d7000e13ec24d844500320c4402a8e210d72181c344855b067a072202ac0190b62014436b831105ce001419385cb0b9e001c27d84a50936025427f844508de0d841ef966d03da3d5c4bc873504ba123200cc0510b621b5c27f831700a216c436b800709f6126c0028055254a0c9c04c837f00320cdc0d040198b6204b41a582e709fe13ec222800708de1ad42ee961d003254f42c785eb0d5502663cd83750391015622285cf09f6001c23781e318f9) (q (ReplayFast.packedGroup 6 0x116c504408787c6021a035c03701360a1a034cf91006e3e640148f8b12f611f47ca403d805600dc00182552b2e097c01e806918e230240088acb01b2086c08387bb0f824adc44888e10eaa15a2034c27912e900f67cc828905323d7c96682ad00222b2c154810300d63122015c9750006097cacb85a104aa199c01b8f990cd219ac2f085e500560a2400880371f32199c05689231e463d7c7c88d3d05520dfc191832f1ede031401e869d0d32029201ec3ef1f1e122c0348175007a04a411d40c580221eec41881031c222bb2015c011006e3e6405689231e463d7c2f88f911daa0f3c7c683e301c20f940448f6f05b20dd41238969009e1c0401587e90102391401e8f8b02ea005c1ea402b87da21242bc841b08321a64015894d181d02b616c809b8532096c15c837507c60f9422f85d3013502ae03c835c811f02ac0cf808f001a00dc04786790f2e2b3405582b3289a1c4c3a684ff015a042c369810d02c102b601b82b3150e1d32010c3f500421022055c2b30702027e01b95de811f135401b8005070e49dc0038037000a13541ed408d8d1600e2043c375036101ee2728b5c807f002c240803b07f601ec58a803f088d01fe27f8f9a80f712040518233050e099c14c8c2500f6020c57980d90522201c3e18107043633ca03dc3fb2c2a111a01fc68d0cfe375c4ba85ef0be23e3c7af84d31ae20a6412d927e80170984001d19d001605d4047803f22fe000c04f913f006e468c03d9597010e43d44758841114a12046be829900fe051417b86672236038415c4087801605d40018037234600fc8bf8411011d01ee005807b02e9002e01b91a3000600fc8bf8481007616940519193093a23ac42387cf0f7202b4917800b02aa01e4062403f8006464c01f846f090e46748c584fd02ea04ac277919a807f13f40ba8003014600dc8d1919d093a076c17e40039ffa000c8c98037234600a40554003807e027c89f91930006122c03f806902ea00f401b91a3005245fc13f840521ea132c6be84f1252e0b9c4f480452b2e528c35385f2807f027c89f91930006122c03f806902ea4694779803e80d3005c2b04003a326000c01fc02922fd000e13f800302ea46741fd809f227e00dc8d180e700d201ecacb808709f20372001d19d21ea00dc8d180e7231639dc01f8405107e210491888a529da380c28c8517245a02342d285ef1c161f9431d88d70c921cb40728853000622e4457885d256e20742578297293e1a640be40c588823e5a055d17f08fa467204fc9770882464a047c4ff234901fe041919280f714941744069a346462c8ce91a50e5e36c44e0884080cf0b14202405580f6031a023c441007301a401c808f00ce47a4055807f04fe019c8c880690082011c15a86670e620c244ee805508de11cc2f8856121fd01fe0478069006e01fc83f86a123dd01fe034808f036e010403f809f0d4205d203fc08f00ce47a2023c047000e019c8f48067015601fc8c840ab806e019c8f3407f80d201fc0db8041013f199c05f407f8232011c0988067002e457a033c069013e00dc03f808f00c2019c02386890cfa00dc170808f0082199c6be8c53192e0314871409f811e019c0808d7c811f001c023407f80fe010403380370cce05d483f873518a501fe03380470296027c6be4067806e01a423e9195008e001c6ed91ee808f011c8c9806706120c1c8f684ff20f9019e023803723d601a408f91030cce01040338b4c80d708640da4061829201aa023c119008e023c23785dd023e01843338069028601045fa4047811e03342ee82b3008e01fa047c0ab0bba048c082808f011629a2047c1d1039e023a091c0ab023e01842ee8037056a199c0348261029a050c0e683fb008217c400b8dd70ac23eaa055c255015604941838122824b022c85b4123a88601a2055c0690bba170c055411f84fe046601c806880c301a401b85dd058600e401b808b273900e608d8061006e047c01c8147029a12046be8307015500e601c800707f6018401b81190235047e1fd8061006e046c0918133000e04669ea811f1afa0464092413380c207340918061023616b401b865f10f6051c04388eb108e1fc405585a3225a09847b941238072018408d8037028e12044ee80aa807304cc35a85ad023600e403082ad006e199c091925f1afa277442082f7114a062497b832f222d0626871925d0232147a091c3fb024504ce0308037023604cc24081e4826727740994061888a0182091c037202904660db802f192d018617080370236046403083fb2722097caee4119855a01a401b8d7d00e20b9c080811927621a0451d411f806e199c8f78fb7121a441a088c925022102fe9a780bf0fda15dc1e9411b823640740348ddb1ff1046e00390190966097c0228fea8137022404d8206818f0a3c17d8307021500962d58024817f1cc402a40b984a23d62033c47d23c9004604180670022584c217887a8023020c00880c700ce083c00380bf00020ac4155808328860b9c0db816f017102fe00880c7001900460418011010b0fec034401180ce020c15580850002004476a80bf10f61a8400384b68023020c0008067055602140088d7d088e027e00381b68023020c00080670022027c0e08ed50d42111c00393d4810b020c27e8001010a03f61739442810b020c03384fd05560ac40918dbf01fa) (ReplayFast.packedGroup 6 0x4ac67a82191a8620c495b82ad26be308a01cc08d007200dc01a809d007a45aa01cc08d006a00dc01c808f14ba054a01cc039086a023401a80370496023e1318039011a00dc01a80470866139a037cce1025633d406d836f00dd023610b8037247600d4143407f8b6a00aa03ec433007101be67a864d0255014606b8106806b011c04680350696023c10b82370566014403680b91d3e33dc0958cf503fe1c3c6704051807200d4159837f046e085c0c5803700a20cdc03e807f00de0b041308fad08e6148203fc0b501ce11c403f40e78a4209848e340b581ce11f423b85fe80fb2b541134051831600dc7e0805101ce098412a8f4f08e63d32028c0390d1a19fc01a8237056608bc1bf821703160d2c047809508ce0a5405a84f11ea60b7c4e4400b801600aa01ac03505660ab404780a3042e06e448e820303a601440bd807d183100d601b818b0d720664153803508de06ec4d74035831609fc0208035006e199c12382570b9a069c31088a9115621143f88401259e453a12bc4ff0331091e0208037229a27741309173000e45ba01ac0370cce44e48a090e9006a0c145fa41998316066400389750316066415984f1048e02ec0678257008200dc10b82df135e05fc05c4247811e0acc020818b0d722c540cc8007055a111c26a81a5048e4aac51d8317059e02ba12bc0370176033c03689af042e0b7a0ccc185006e11d40cc86672886453c05f91388333510c8a6418b801a125401c417f9d3e07fa04ec03d06be11e48ac407d81b603646158c29063a2c92020c0411efe10cc7c04041808200dc7c34041808201f401540419f0611f4020802b0e6a019c0cc407d8b4a0fec30789a302fe211c3f88f21007601f49a7803e80fb183c4d18f210316199c1198f7f0076169492f8d7d107e211c173922d0f7220b403e8f5d0532066c01583d7061202741838f891eda042c09d94490706095c1df87351f05095e0e28f8280fb35e403e851d01b20fdc10696348317183c4d1802b03161d847c1418b9efe062c454425184c24322125c0e7079201bc23c91de817332d405c806d05a632e2124c4490161090e2248241819e245a11dceab0a1508e62f2823882fb0b640be8b2f05a6311a11cce6525821d6c1cd423789aa00e2117c2e92b2d0136064804c845b00dc5d641f18072066a044c1f1011108a601b92d8840b0b9c12141fb8afa0812065c1fb0195089e3468362844b18645b042238482066a0e4c4570391087e92681e928c9085e2678038842b332c6638bc5198a2a042b242139afa08c4749896e841f0da42f283f30eb61bda079c0f3060e0c0489e40f386d6042a04dc3750552091a035d50101e50046008806a80a7004404d4005800a014a105c005073d014600880508133004404c42078022082a102c0050765057e008815e832f00440cb41ff8022297a0fac00504c907b600884bc82f700440bd40f3800a03ca0f3c0110689032e00280ca83cb001419541e1802211920ebc01109b5074e008833a83a3004428241cf800a294a0e6c01103e905ae008816a826b004409a41cb80220e2a057c011015d0726002895e8383004421241bd80222c320c6c011031906ee0088560837300444e141b7800a24a20dac011279106c600894de835b004456841a5802235da0d0c0111bed034600880d081ef004407b419b80220ae20cac011044906260088aa082fb0044561416180222b220aac011151d00b6002802c829b0044549414b80222aea0a4c0111531050e0088ae482670044552413180222baa095c01115e104a60088aca824f0044546412580222a9a091c011153d047e0088a9a82330044548411580222a8a086c011151504160088a948207004457340e580222ba206ec01115d9031600884d88173004457140ad80222bba052c01115ed020e0088a9c80ff477c1308fae80d309848b8403f9eaa001c79680b91f1100f61af8483134100c609b80b2805700ac01b8f98805700ac7c5807f1e4601a40018f910b363e54241803d090e3e3c2f78031007e3e6c3978623114613dc918876b1f2500fe0158f8b0a0200c603f817500623c747c8802b1f1600f42438f8f0bde3c8c7ca84831bea1ec43dc923111561dac8fc8f9309ea3e6a01ec07f1e463e54241802b1f1613f40d2402b87f601fc791806912ea565c015803705ce3e647ca8083007a00fc7af84a32c2a0a647c6806907f601fc79180371f3200f47af84810076000c2cf925f107e210442488a5058e18847cd872314764aac124804f065e0454465408380d225d401b8f991f2200acacb807f1e46020c33381271ebe0a6415c80e11ede0bdc17a82d11f3501fe1428f9900d23e4413f8f5f014a11bc24a8f951f1601040568f9b00fe05d40eb8d7d1efa019c17382f52b2e1c8c0dd8f6e80ff0a147cc827f1ebe02942378f911f2a12547c5807f015b01043978066814b3e5405281751f2200a47c582851f3201a423e81d71afa3df417382f52b2e0df41978f6e814b01a4052801712e902967c880831bee00a47c582851f323e549eb82e70d4501a621f8f90807b17c46018f8a80573e444ba9597006e3e64015803d00d20a2414c8f5f259a3c8c01480030b4254447c54069806e3e6400185a11f22004412d80691e464d2c3f588a509623e3c035868d0cfe114c052846f090e25ea052c037050e)))) (q (q (ReplayFast.packedGroup 6 0x29e05380b11286020a058c0750266048c0318791006e1c1429a80b111b6090422494ae8163048c03a81330a6a1c140258021022a029c11086bb00c64bb41d794510299029e0258021022a01d40998123020a05c408f4075824604540318791078e01d4082816b1a8620d4464811f01d651ea03ac0630bca1abc003803701861434036800307b9012e1a8804b0d0a04ca025c04b022a01b4091853f00c618640b480a700ea0aa409385e5079a192c090866e814f1c1c394814c81170aa40934075822a01b403181230bca0bfa025c06300da18643c28169009649e40318619020a048c0b5804b0a7e02dc44b898b075620ec35a814d063e0b3c0d692888097018c091816b0b05009e1b2819c80430b64013802102aa01d415482d9004e012c010814b02aa3adc44888b5034501d618e817c80ab13240784027804e008402a82d905a62c7a02ac0210436246c025402785520b64013817c80a301d4028404b80420b6402a808b00950286054814e813f1c4c1144027804e0082045c21b2c6202aa010cb372c620082038c4811af90086010816100e22cdc154808a80e30e04038408b980e036494f87c31172068c16c4071807601040538160809f013c66e80dd008633540388bcd25021e44103808b2802307a045c04f19ba010c66a8071179a4a0444688ad111620742a187910512022c04f8c950d56159c93889890e0e0de40778d790c2a116439d409f809e337466a8071179a150c06e8043271e19dc660844901bd022e0278cdd01ba010c0388bcd017203fc6988c9480e3013c66e8cd5040e010c01b8071017205b429f8583111a224442a88b50b2e307c8f380150116028c2428449035247f420f81f48117010c03880b9009e337466a82070b06224445a8597183e2234456853f1a6249f464a81132ac501c60388cc108ae4fa40d4876f0196132491b4071806e090402180dd04923352027ccd501ba010c027808b179a4fac03893a88117013c51f817d008633543c88b6302a233244a386da80e311240588cc0809f335406e80430172027c0228bcd0b2a307c02781af02e5013e021879101ba32544cc8900808b027c0c9403b8876110401d81ab00e2129201dc045035601c4220811b08760004222803b03e20a24045916311d620fc916804e8117110401d81ab00e210ec22295d304be5972027cd79014243aa01dc03b035610ec220807101165aa4039804f2bbe2f3a027c11b22be071489d403b835610ec220800100e2046c01d8431088a03e4201883f10822124452808b01ae45848a8915f016a170402781db021d013e0d5916300da13fc2919165009e0514397841b2d3e33ea06bc00103c62f3a045c1ab202901c60228441088a022c038408589e2082a014c029010903460368079014900d601a8222802300d40084053806a014a064c03501d1031601a8346816b00d40f0409d806a075204ac0350381024e01a846c811f00d4097408d806a3aea044c0351c4101f601a8bba80df00d4a95406b806a4c6a033c0350335018e01a818880bf00d45c7405d806a04c202ac0350251012e01a8b38808700d466c4021806a31c200fc03519a5006e01a8b60802b00d40624013806a33e2006c0350479000e01b95df001a000c0248015006e0e043cc8021002621c4b5e8b9f0b89004e01a80210006004c06680a300860124064801b006e4fe400683810f3217d402580150e46001ca80941700be171403689e903c209fc03c801e804300d40018013019a028c02180490192006c01b93f9001a0e043cc85f5009600541fc838d000e13c4a8092d9059a505c4ae85c50e2203140e680f50126510c4d6400d8146000c0218049019a032400d803727f2012c00a80132bc200843cc83e704fe17d40f781f325de01541fc805d10e2003202ec007031d0086af080a3003654244a3810b00ba11d435a80f302ca058c01a8037060a117401081c318622f2202ec03507f205f416c8581057a055a00dc0370e261d34aef92d9000e13c41c08947294601040859677018e075c037801a801b00341a789470f320f9c2e2948e801b00d401b800d039a2454513401b806a54240be815700b220e44ce8ba925460582001c03500ba00dc391874d27f2577c36786c9000e006c1c0837d05521e64a0b83e303ca000c0358063083a079a031c035039e02f420e80c510f5000e1be832307020f8c154834b000e09fc0708089048a16cc016943509fe034423786b5006e101c278800313d2098400fc18500560c1c79d8f4300ce3cca001c185006e568c16c8003042600d40eb81cb0bca31948ed8c708007568c14d8003003e075c0e1944320d9007e0c28212803701740cf80370e9a001caef827f00c6006c0118091012a02f40bc801f26de512406383f9031d018e01a805d006e577c3a68007033e034423784ff080e018c4a382a900fa00ac04682fb011e070c5ca8bab024a24c45d4408fa8863cea046c0f3091901f612e80638082042c4ba83070c6a070c0eb405d806e1d3400381870116018c02e80350e9a1b3c364950100d61e640e8406f838625d2023c035044a2d9201ac237006900f67e08731007303b409c4035811a00d401b803900fa2cfa01cc2b300da00e41a580b902fe02e401c834b1d3e085c0374039856600e4ae9803901723a7c02380390172085c35c823319c2) (q (ReplayFast.packedGroup 6 0x1f243f681bf1975007601d8013061e0c440008439006e027401c800f1f821f240458f528027000427e875f0001003606483e080030004017801d001a004a00ec001003a0084027803b023a0c2401f4001805e0b9c000400b8076002a017c02f00a200741548021006e007401d8377065e565c18380fb001e04ec24980b30669003e01d800e80a300bc028801d05520dfa028c02f05ce0cbc018d443008900be01380050061007600e8005005d0116022825304a1011601d8c8a805f00bc03380e1003a008401d8045000e0a8433d81750d421be2022c02f00ce038400e8021007608bc183800f801e098402d401d805e00dc18885cd061e0b9c01d806707ae038406087ed105200740d994430076158c0258211004700ec011401d805e00dc1738311061e019c1eb837501c20114217808f011200ec2e680c10fd622943f6882911421fa442494430ac6012c00e8383077a1cc4011cfa704a6432a00ec06701c20f8c01b809705ca18dc1438023003a03dc0d084a708de07dc8d3404b807615ca022c03b0b9a03043f6882911420614acb8fc1001200e41de838329b6510c05f86c12b321de201ec00500b2001c0184013800e004a017c02f000a0b9c0138001a88610fc000402f80b2001c0178031807600841b5810b060e25d2017c007004f03f400fc03b003d00561a98a368027001402c400fa066094c7a04009807a565a002c00508560024007800909fa008427f8013009206f405e822b192d004e01b84a5202a01cc01b874d00c202940098cf7041a1e442b48891116a33ec00980a5004e02e415481a3184d002601b84fd000a002427e803702b601b427f8005081e1abc0308cfb19d202942638cf68013002480a4005804200ec01b8055008a13fc025817909e60e042ce837d018a0aa400281f904020cc419c8031002a0a1ca5181fb04f90016022804b070213cc27f805500760084002808900ae005409d802f00a10056276807f170201e40cb4005808a012c1be859d070213cc00784fd09fe015401b803b004214bc00285850b0e1b9c02b805d09da04ec3b98e250166176c1438491002a496202ec34d0992018a02bc00f02f2528c0af804902de02640e481bc800b13f401b84ff0b720e04154837d001e05e401d8021255634d409d800500a302cc0f6404b808a012c027c2a90701012e022806707ca088401b8017050e00ec1be816703b2507c22a9543072d005625c8014808b008402a8051008a13fc900813b006e00ec02b89751eaa0574143826700960c24027404b804258c41b4804b1652017c04f8b8a808b13fc010803b00aa014402b9201027601147aa815d03d9015e003843f0201014602b82a909e613f427f80370076008490082dd040a04ec024828700ba01441a6819106ce0d3a02ec9170efe124202bc4ff006e00ec0108067040a01241ac81590239015627f818080a301040d383ff01a1013e0348040808f46b4893862d2379011614c8f54803f09ac5a0401b803201f404987df1779006600d8037009e1794037801f008e01440258b590f8a206400c80a3008a112448b80b880a3006c027801f008e05ac169863f0285011e0728b5f0d8e32f200fc04f0036007c0728b5f2d3e331a00fc04f02d6006c00f85e506e60b4c02b8102803f007c05c804f003617940258045008e4d82022c5410a7e2c3c0228b64808f007c05c80470036184c30b893b0096013c03785e502d62d6cafe958b014e57ec36e888f1122191c1e3811110da1f042a080a1049a02a402881eb01aa01dc11d821e803f013c037801b0bca05ac01b84c900aa007c0f8822d0986038c22480ad0162085436e805705da0dcc088872500f5013e0b5801b006e335406e8b6300f2017405c804f1982132403581f0809f037402780db2516137c3dd84dd10ae090c9c0406b803605ac06e8b6300f2017405c804f199e33543c880370992007c10e822d19ba11245328bcc80bb013c6678cd50f22037442f8533049a222ca00855f09be2f344398c1f0146034c0f480db19820174224939f28ce3374a318c9480bb198c2378037098647f404a842d09cd010e2d7806a803f101c00185d68037010c00f805d04360234055801a816307c4a35803b085e051a056cb65015a5a7c66540a7826a08e45b1409f8d0e57f204ec15900cd022e24183ba81070c64900802080eb0c5c063802080c702740cb8b8104121b1c169969f19f9016623a83210041012e025810d039601d4031812325a2224445a8059020a04540d1808a80b3048c1eb810500ea06e402c407580ea020c025810d0a6e048a03ac12300c6027c099804b021a4a044478891119222d403a8021041e045203ac075013e04cc031804b021a0634053814d0e3e06bc1d182672502222c95b858b0232018c093864b046a0a4a053d281111a22b4958888b103a150c38383b10ace36ac20992ed0b12008204fc0a7013e01b2053c1230e2608a40828a3f03623a7a03ac075014e01b203ac0750266027e09180370096043404f81052bbe00840d892e0814f01d4099871304520414031811502464f8c127814880eb048c025810d27fe0aa4082404b80c6048c3c8804b0042045403a81330d76029c03686190a7e02c4041870514220f2a058c12300ea04cc053806d0a7e018c30c804b0042045435d803709d247d49a385e523e1) (ReplayFast.packedGroup 4 0xec7e087c900e20112008d5a900cd00261738008801f11bc000801f0696007406680cf017a09fc2378001080e004c1738d7d001e1774003831f0b9a00441198043004a0aa400c80c906fe5424191823f0ea607740168033015e04f4165402582ee019a008c001007604240118d27009607f42b1400f88de004c1738d7d080e007406680cf017a09fc0058045001e0aa414f837f064608fc01681952b4635f4000803b026e05040c2821304c2449c8e390fd05ae46f2007c40708de004c1738d7d008a0074005827f000200ec76a84470916004427f800f04c2149a008c00b2b460b9c000803b063e030427887e90fde26b49168861108a011c1308010803b11bc000801d003f020c0038407007a0b9c6be801e800b0014010401d88de004c1738d7d00760a1c029840706f6008c022804b0102001c3f687eb0ac622842504013804200260008009000e004a004c0090041003e000803b1ee23e9c7b081fd1f510016002800e802b00ec12f826100810026002800113d209840044013800a5af2008c001007636c47b885bf070a3d82007c001027e001c00a4009800200ec015830705de3cd2000c00109f6002400280010872002401082a100150026000802905ce000421c803b003a0f5c01b8013061e0c4400891fb004a08c4005800f0012))) (q (ReplayFast.packedGroup 3 0x8401d8287001610e4003843f06f6173411887ed202a22846be801d0095002e00984fb004200040e3400380120084007800100a60a1c00180070b9e1894012831f00ca0ee415481950b6606d2001c0090042014c1438029000200ec0018017009a287418f86d3003e02ec00b8001002206dc0424003801600240108053050e00a41a5800f00020694001809b0da600641bf9509006a003400d86d50259008e0188007000200eca21804b1a4e008c2b185d50211007e15483e307ca0dd40c14003801e069413f802100020c7c02481b5022e000c04894430a4e024c1548086803b014c000803b1a4e008c0ef85628027) (q (ReplayFast.packedGroup 1 0x541738004800300240018001000e020a004c0210012002c0018501004d002e001800100e9002600180010105000e0048003001609fc01480228017) (ReplayFast.packedGroup 0 0x1b80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34743 : (runProg 6 (evenMask 217) (s34743,get4 s34743 0) p34743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34743 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z6993,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R Z4498 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1735 u36 36),(R Z5192 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6268 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3745,(R Z7157 u40 40),Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4724 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1943,(R Z5604 u112 112),Z1943,Z1943⟩,⟨Z2897,(R Z6530 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R Z375 u40 40),Z3992,(R (R Z7470 u40 40) u110 110),(R Z375 u40 40)⟩,⟨(R u18 Z1302 18),(R Z4894 u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 Z2182 106),(R Z5832 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3124,(R Z6691 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R Z7695 u94 94),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5047 u76 76) u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6058 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6822 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7032 u110 110),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z4540 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5463,Z1810,Z1810⟩,⟨(R Z2777 u22 22),(R Z6336 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z244,Z3808,(R Z7328 u110 110),Z244⟩,⟨(R u88 Z1162 88),(R Z4748 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1974 u110 110),(R Z5698 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2940 113),Z6559,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z399 88),Z4038,(R Z7590 u40 40),(R u88 Z399 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4955 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2321,Z5922,Z2321,Z2321⟩,⟨Z3175,Z6719,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4336,(R (R Z7729 u94 94) u110 110),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),Z5103,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6096,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3635,Z7104,(R u18 (R u1 Z45 1) 18)⟩,⟨Z961,Z4618,Z961,Z961⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5530 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u86 Z2799 86),Z6438,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3848,(R Z7352 u94 94),(R u86 Z285 86)⟩,⟨Z1242,Z4814,Z1242,Z1242⟩,⟨Z2025,(R Z5730 u124 124),Z2025,Z2025⟩,⟨(R Z2988 u42 42),Z6592,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4087 u76 76),(R Z7641 u94 94),(R u65 Z447 65)⟩,⟨Z1388,(R Z4982 u76 76),Z1388,Z1388⟩,⟨Z2363,(R Z5988 u94 94),Z2363,Z2363⟩,⟨Z3208,Z6745,Z3208,Z3208⟩⟩,⟨⟨Z689,Z4380,(R Z7763 u110 110),Z689⟩,⟨(R Z1525 u22 22),Z5139,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2597 49),Z6131,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6881,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R Z7125 u94 94),(R u65 Z117 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4692 u107 107),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1911,Z5565,Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6491,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R Z7394 u110 110),(R u15 Z317 15)⟩,⟨Z1285,Z4848,Z1285,Z1285⟩,⟨(R Z2104 u42 42),(R Z5792 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3036 63),(R (R Z6639 u40 40) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4130,(R Z7670 u40 40),(R u106 Z492 106)⟩,⟨(R u20 Z1405 20),(R Z5009 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6016 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6783,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4450,(R (R Z7819 u40 40) u110 110),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5168 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2654 20),Z6164,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3463,(R Z6935 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,Z6998,(R u1 Z9 1)⟩,⟨Z758,(R Z4506 u124 124),Z758,Z758⟩,⟨(R u100 Z1750 100),Z5428,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2744 113),(R Z6280 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R Z7296 u94 94),(R u1 Z207 1)⟩,⟨Z1129,(R Z4732 u124 124),Z1129,Z1129⟩,⟨Z1953,(R Z5640 u107 107),Z1953,Z1953⟩,⟨(R u88 Z2903 88),Z6536,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4002,Z7487,(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1306 18),(R Z4900 u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2210 u44 44),(R Z5863 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6699 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R Z4182 u124 124),(R (R Z7708 u94 94) u110 110),Z579⟩,⟨Z1455,(R (R Z5051 u76 76) u112 112),Z1455,Z1455⟩,⟨(R u113 Z2532 113),Z6064,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z6828,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7056,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4548 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),(R Z5484 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2782,Z6347,Z2782,Z2782⟩⟩,⟨⟨Z262,Z3816,(R Z7339 u110 110),Z262⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4756,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1989,(R Z5705 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4046,Z7609,(R u1 Z414 1)⟩,⟨Z1363,(R (R Z4964 u76 76) u124 124),Z1363,Z1363⟩,⟨(R Z2342 u110 110),Z5955,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3186,(R Z6724 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R Z7741 u40 40),(R u79 Z657 79)⟩,⟨Z1503,(R Z5111 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6847,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7109,(R u65 Z66 65)⟩,⟨(R Z965 u84 84),Z4640,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6450 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3860,Z7359,(R u86 Z290 86)⟩,⟨(R Z1257 u17 17),(R Z4822 u112 112),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u100 Z2057 100),(R (R Z5741 u107 107) u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u106 Z2997 106),(R Z6604 u40 40),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z455,(R (R Z4100 u76 76) u107 107),(R Z7648 u110 110),Z455⟩,⟨Z1393,(R Z4991 u76 76),Z1393,Z1393⟩,⟨(R Z2370 u42 42),Z5995,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6767,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z693,Z4404,Z7767,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6140,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z6891,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,Z7131,(R u65 Z128 65)⟩,⟨Z1037,Z4700,Z1037,Z1037⟩,⟨Z1920,(R Z5577 u112 112),Z1920,Z1920⟩,⟨Z2860,(R Z6500 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R Z7423 u94 94),(R u79 Z331 79)⟩,⟨(R u18 Z1290 18),(R Z4855 u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2115 106),(R Z5806 u107 107),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6644 u40 40),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4138,(R Z7682 u110 110),(R u106 Z504 106)⟩,⟨(R u20 Z1409 20),(R (R Z5023 u76 76) u107 107),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6023,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z6790,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4458,(R (R Z7829 u40 40) u110 110),(R u15 Z732 15)⟩,⟨Z1659,(R (R Z5179 u107 107) u112 112),Z1659,Z1659⟩,⟨(R u100 Z2685 100),Z6236,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3488,Z6974,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7012 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4520,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,Z5445,Z1783,Z1783⟩,⟨Z2755,Z6290,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7301,(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R Z4738 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1960,(R Z5659 u112 112),Z1960,Z1960⟩,⟨Z2912,(R Z6544 u40 40),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z4016,Z7577,(R u88 Z385 88)⟩,⟨Z1318,(R Z4912 u76 76),Z1318,Z1318⟩,⟨Z2300,(R Z5868 u124 124),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6704,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4314,(R (R (R Z7714 u40 40) u94 94) u110 110),(R Z589 u44 44)⟩,⟨Z1470,(R Z5055 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6079,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R Z6832 u40 40) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7064 u110 110),(R u1 Z37 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4598 u107 107),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5509,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u86 Z2789 86),(R Z6408 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z271 u22 22),Z3827,(R Z7343 u94 94),(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4763,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2004,(R Z5719 u107 107),Z2004,Z2004⟩,⟨(R u113 Z2958 113),Z6572,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4064 u76 76),(R Z7617 u40 40),(R u1 Z423 1)⟩,⟨Z1370,(R Z4970 u76 76),Z1370,Z1370⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨Z3195,Z6732,Z3195,Z3195⟩⟩,⟨⟨Z669,Z4360,(R Z7748 u40 40),Z669⟩,⟨Z1510,(R Z5123 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R Z6865 u40 40) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7116,(R u1 Z91 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4676 u107 107),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1893,(R Z5553 u107 107),Z1893,Z1893⟩,⟨(R u63 Z2824 63),Z6460,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z295,Z3864,Z7376,Z295⟩,⟨Z1264,Z4827,Z1264,Z1264⟩,⟨(R u100 Z2063 100),Z5746,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3009,Z6618,Z3009,Z3009⟩⟩,⟨⟨Z471,(R (R Z4108 u76 76) u112 112),(R Z7653 u40 40),Z471⟩,⟨Z1397,(R Z4999 u76 76),Z1397,Z1397⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6772 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,Z4411,(R (R Z7799 u40 40) u110 110),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5157,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6154 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z6920,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7136,Z141⟩,⟨(R (R Z1048 u17 17) u22 22),Z4708,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1929,(R Z5581 u112 112),Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6518 u94 94) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3931,(R Z7434 u94 94),(R u79 Z343 79)⟩,⟨Z1294,(R Z4872 u112 112),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5810,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3084,(R Z6652 u40 40),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z513 15),Z4146,Z7686,(R u15 Z513 15)⟩,⟨Z1413,(R (R Z5027 u76 76) u124 124),Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),Z6808,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4478,(R Z7849 u110 110),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6246,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z6979,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z7019 u40 40),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4532 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),Z5456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2767,Z6312,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7321 u94 94),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z4743 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1969,(R Z5676 u112 112),Z1969,Z1969⟩,⟨(R u49 Z2927 49),(R Z6554 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z394,Z4030,(R (R Z7584 u94 94) u110 110),Z394⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4918 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2304,(R Z5872 u124 124),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6711,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4324,(R (R Z7719 u94 94) u110 110),(R u15 Z621 15)⟩,⟨Z1492,Z5097,Z1492,Z1492⟩,⟨Z2541,(R Z6088 u110 110),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6837 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3618,(R Z7075 u40 40),(R u18 (R u1 Z41 1) 18)⟩,⟨Z934,(R Z4608 u112 112),Z934,Z934⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5521,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u86 Z2794 86),(R Z6424 u40 40),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3831,(R Z7347 u94 94),(R u86 Z276 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4767,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2013,(R Z5723 u124 124),Z2013,Z2013⟩,⟨Z2976,(R Z6587 u110 110),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),(R Z4078 u76 76),(R Z7633 u94 94),(R u65 Z437 65)⟩,⟨Z1377,(R Z4976 u76 76),Z1377,Z1377⟩,⟨Z2356,Z5982,Z2356,Z2356⟩,⟨Z3199,(R Z6737 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z683,Z4368,(R Z7753 u40 40),Z683⟩,⟨Z1519,(R Z5134 u112 112),Z1519,Z1519⟩,⟨(R Z2593 u82 82),(R Z6125 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3380,(R Z6870 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z7120 u94 94),(R u1 Z103 1)⟩,⟨(R u20 Z979 20),(R Z4684 u107 107),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1900,(R Z5557 u124 124),Z1900,Z1900⟩,⟨(R u127 Z2840 127),Z6472,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7382 u40 40),(R u15 Z308 15)⟩,⟨Z1273,Z4838,Z1273,Z1273⟩,⟨(R Z2080 u112 112),(R Z5750 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4114 u76 76) u124 124),Z7665,(R Z483 u42 42)⟩,⟨Z1401,(R Z5004 u76 76),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6778,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4420,(R Z7812 u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1627 u24 24),Z5162,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z6925 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3738,Z7150,(R u20 Z158 20)⟩,⟨(R u86 Z1058 86),(R (R Z4716 u112 112) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1933,Z5585,Z1933,Z1933⟩,⟨Z2886,(R Z6522 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R Z7446 u40 40),Z353⟩,⟨Z1298,(R Z4879 u112 112),Z1298,Z1298⟩,⟨(R u106 Z2172 106),Z5815,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3094 u44 44),Z6664,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4160,(R (R Z7690 u40 40) u94 94),(R u15 Z525 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5034 u76 76) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6040,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3260 127),Z6815,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4490 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5188 u112 112) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,Z6255,Z2724,Z2724⟩,⟨Z3521,(R (R Z6985 u40 40) u94 94),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R Z6994 u40 40),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4500 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5419,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R Z7167 u110 110),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),Z4726,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1944,(R Z5606 u124 124),Z1944,Z1944⟩,⟨(R u88 Z2898 88),(R Z6531 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3994,(R Z7471 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1303 18),Z4897,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5853 u107 107) u112 112),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3125 63),(R Z6692 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4174 u112 112),(R Z7696 u94 94),(R (R Z562 u76 76) u107 107)⟩,⟨Z1447,(R Z5048 u76 76),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6060 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z6825 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7034,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4542,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1817 u107 107),(R Z5477 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2778 u22 22),Z6338,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3810,Z7330,Z247⟩,⟨Z1167,(R (R Z4749 u76 76) u124 124),Z1167,Z1167⟩,⟨(R Z1975 u110 110),(R Z5702 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2943 113),Z6560,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z401,Z4040,Z7591,Z401⟩,⟨Z1341,(R Z4957 u76 76),Z1341,Z1341⟩,⟨Z2338,Z5942,Z2338,Z2338⟩,⟨Z3177,(R Z6720 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R Z7730 u94 94),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),Z5104,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z6844 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7106,(R u65 Z62 65)⟩,⟨Z962,(R Z4628 u107 107),Z962,Z962⟩,⟨(R u100 Z1863 100),Z5531,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2800,Z6440,Z2800,Z2800⟩⟩,⟨⟨(R u86 Z287 86),Z3849,Z7354,(R u86 Z287 86)⟩,⟨Z1247,Z4815,Z1247,Z1247⟩,⟨Z2027,Z5731,Z2027,Z2027⟩,⟨(R Z2989 u42 42),Z6595,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4088 u76 76),(R Z7642 u94 94),(R u65 Z449 65)⟩,⟨Z1389,(R (R Z4987 u76 76) u112 112),Z1389,Z1389⟩,⟨Z2364,Z5990,Z2364,Z2364⟩,⟨Z3214,Z6746,Z3214,Z3214⟩⟩,⟨⟨Z690,Z4392,(R Z7764 u110 110),Z690⟩,⟨(R Z1526 u22 22),Z5140,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2598 49),Z6132,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z6882,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R Z7127 u94 94),(R u65 Z118 65)⟩,⟨(R u20 Z990 20),(R Z4694 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1912,(R (R Z5573 u107 107) u112 112),Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6492,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7395,(R u15 Z318 15)⟩,⟨Z1286,Z4850,Z1286,Z1286⟩,⟨(R Z2105 u42 42),(R Z5802 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z6640 u40 40) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4132,(R Z7671 u40 40),(R u106 Z495 106)⟩,⟨Z1406,(R (R Z5010 u76 76) u124 124),Z1406,Z1406⟩,⟨(R (R Z2476 u40 40) u44 44),Z6018,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z6785,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4452,(R Z7822 u40 40),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),Z5169,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2656 20),Z6166,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3464,(R Z6960 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z6999,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4508 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5429 u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2745 113),Z6284,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,Z7297,(R u1 Z212 1)⟩,⟨Z1141,(R Z4733 u76 76),Z1141,Z1141⟩,⟨Z1954,(R Z5652 u124 124),Z1954,Z1954⟩,⟨(R u88 Z2904 88),Z6539,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z380,Z4006,(R Z7567 u94 94),Z380⟩,⟨Z1307,(R Z4907 u76 76),Z1307,Z1307⟩,⟨(R Z2212 u44 44),(R (R Z5864 u112 112) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),(R Z6700 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z586,(R Z4184 u124 124),(R Z7709 u94 94),Z586⟩,⟨Z1456,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1456,Z1456⟩,⟨(R u113 Z2533 113),Z6072,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z6829 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R Z7057 u94 94),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4550,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5486 u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u86 Z2783 86),Z6402,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3817,Z7340,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4757,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1990,Z5706,Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4050 u76 76),(R (R Z7614 u40 40) u110 110),(R u1 Z415 1)⟩,⟨Z1364,(R Z4965 u76 76),Z1364,Z1364⟩,⟨(R Z2343 u110 110),Z5956,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3189,(R Z6727 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z658 79),(R Z4354 u112 112),(R Z7744 u110 110),(R u79 Z658 79)⟩,⟨Z1504,Z5112,Z1504,Z1504⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6108,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3325,(R Z6856 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7111 u40 40),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4644 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z5540 u124 124),Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6452 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z291,Z3861,Z7360,Z291⟩,⟨(R Z1259 u17 17),Z4823,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2059,(R Z5742 u107 107),Z2059,Z2059⟩,⟨Z2998,Z6608,Z2998,Z2998⟩⟩,⟨⟨Z459,(R Z4102 u76 76),Z7649,Z459⟩,⟨Z1394,(R Z4993 u76 76),Z1394,Z1394⟩,⟨(R Z2371 u42 42),Z5996,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6768 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z694,(R Z4406 u112 112),Z7768,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5145,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6143 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z6894 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7133 u110 110),(R u65 Z129 65)⟩,⟨Z1038,(R Z4702 u124 124),Z1038,Z1038⟩,⟨Z1922,Z5578,Z1922,Z1922⟩,⟨Z2870,(R (R Z6507 u40 40) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R Z7427 u40 40),(R u79 Z335 79)⟩,⟨Z1291,Z4856,Z1291,Z1291⟩,⟨(R u106 Z2116 106),(R Z5807 u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3073,(R Z6647 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z505 106),Z4140,(R Z7683 u110 110),(R u106 Z505 106)⟩,⟨Z1410,(R Z5024 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2509 49),Z6026,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6791,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4466,(R Z7830 u40 40),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5180 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6242,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3491,(R Z6975 u40 40),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,Z7013,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4522,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1785,(R Z5450 u112 112),Z1785,Z1785⟩,⟨Z2756,Z6292,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7303 u110 110),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z4739 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z389 88),Z4020,(R Z7578 u94 94),(R u88 Z389 88)⟩,⟨Z1324,(R Z4913 u76 76),Z1324,Z1324⟩,⟨Z2301,(R (R Z5869 u112 112) u124 124),Z2301,Z2301⟩,⟨(R u127 Z3153 127),Z6706,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4316,(R (R Z7715 u40 40) u94 94),(R Z590 u44 44)⟩,⟨Z1471,(R (R Z5056 u76 76) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z6833 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3615,Z7065,(R u18 (R u1 Z38 1) 18)⟩,⟨Z917,(R Z4600 u107 107),Z917,Z917⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5510,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2791,Z6410,Z2791,Z2791⟩⟩,⟨⟨(R Z272 u22 22),Z3828,(R Z7344 u94 94),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4764 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2006,Z5720,Z2006,Z2006⟩,⟨Z2961,(R Z6575 u40 40),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z4068 u76 76),(R Z7627 u110 110),(R u1 Z424 1)⟩,⟨Z1371,(R Z4971 u76 76),Z1371,Z1371⟩,⟨Z2350,Z5968,Z2350,Z2350⟩,⟨Z3196,Z6733,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4362 u124 124),(R (R Z7750 u40 40) u110 110),Z671⟩,⟨Z1512,(R Z5125 u124 124),Z1512,Z1512⟩,⟨(R u113 Z2570 113),Z6120,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,(R Z6866 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7117,(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z973 18) 20),(R (R Z4678 u107 107) u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1894,Z5554,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6466 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3866,(R (R Z7379 u40 40) u110 110),Z300⟩,⟨Z1265,(R Z4834 u112 112),Z1265,Z1265⟩,⟨Z2066,(R Z5747 u112 112),Z2066,Z2066⟩,⟨(R u106 Z3010 106),Z6619,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z480,(R Z4110 u76 76),(R Z7660 u40 40),Z480⟩,⟨Z1398,(R (R Z5000 u76 76) u124 124),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6002 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6775 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4414 u124 124),(R Z7800 u40 40),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5159 u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6155 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z6921 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3733,(R Z7145 u40 40),Z146⟩,⟨(R u86 Z1051 86),(R Z4710 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1930,(R (R Z5582 u112 112) u124 124),Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6519 u94 94) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3939,(R Z7436 u94 94),(R u79 Z344 79)⟩,⟨Z1295,Z4873,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5811 u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,(R Z6658 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),Z4148,Z7687,(R u15 Z517 15)⟩,⟨(R u20 Z1414 20),(R Z5028 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z6811 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4480,(R Z7850 u110 110),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5185 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z6248,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7020 u40 40),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4534,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5460 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2774,(R Z6323 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7322,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R Z4745 u76 76) u107 107),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1971 u110 110),Z5677,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2929 49),(R Z6555 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z395 88),Z4032,(R Z7585 u94 94),(R u88 Z395 88)⟩,⟨(R Z1337 u94 94),(R (R Z4919 u76 76) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2312,Z5882,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6712,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4326,(R Z7720 u94 94),(R u15 Z622 15)⟩,⟨Z1493,(R Z5098 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6090,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R Z6838 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7095,(R u1 Z42 1)⟩,⟨Z935,Z4610,Z935,Z935⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5523,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u86 Z2795 86),Z6426,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3832,(R (R Z7349 u94 94) u110 110),(R u86 Z281 86)⟩,⟨Z1235,Z4799,Z1235,Z1235⟩,⟨Z2015,Z5724,Z2015,Z2015⟩,⟨Z2978,(R Z6588 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z4079 u76 76),(R (R Z7636 u40 40) u94 94),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z4977 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2357,Z5984,Z2357,Z2357⟩,⟨Z3200,Z6738,Z3200,Z3200⟩⟩,⟨⟨Z684,Z4374,(R Z7755 u110 110),Z684⟩,⟨(R Z1521 u22 22),Z5135,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2594,(R Z6126 u94 94),Z2594,Z2594⟩,⟨Z3392,Z6873,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R Z7121 u40 40) u94 94),(R u1 Z104 1)⟩,⟨(R u20 Z980 20),(R (R Z4686 u107 107) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1901,Z5558,Z1901,Z1901⟩,⟨(R u127 Z2846 127),(R Z6478 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,Z7386,(R u15 Z309 15)⟩,⟨Z1274,(R Z4843 u107 107),Z1274,Z1274⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6628,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4116 u76 76) u124 124),Z7666,(R Z484 u42 42)⟩,⟨(R u20 Z1402 20),(R (R Z5006 u76 76) u107 107),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6780,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4422,(R Z7813 u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1628 u24 24),(R Z5163 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6160,Z2645,Z2645⟩,⟨Z3456,(R Z6928 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3739,(R (R Z7154 u40 40) u110 110),(R u100 Z174 100)⟩,⟨(R u86 Z1059 86),(R Z4718 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1934,(R Z5586 u124 124),Z1934,Z1934⟩,⟨(R u88 Z2889 88),(R Z6524 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z354,Z3978,(R Z7449 u110 110),Z354⟩,⟨(R u18 Z1299 18),(R (R Z4890 u107 107) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5816 u124 124),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3095 u44 44),Z6668,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4166 u107 107),(R Z7691 u94 94),(R u15 Z530 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5035 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2525 113),Z6050,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4492 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5189 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6256,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3522,(R Z6986 u94 94),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z6995,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),Z5420,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,(R Z7168 u110 110),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4728,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1948 u40 40),(R Z5621 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2900 88),(R Z6532 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3996,(R Z7472 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R Z4898 u112 112),Z1304,Z1304⟩,⟨Z2203,(R (R Z5859 u107 107) u112 112),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z6695 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,(R Z4176 u112 112),(R Z7702 u94 94),Z567⟩,⟨Z1452,(R (R Z5049 u76 76) u124 124),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6826,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,Z7035,(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4544,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1845 100),Z5478,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2779 u22 22),Z6340,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z249,Z3813,(R Z7332 u94 94),Z249⟩,⟨Z1168,(R Z4750 u76 76),Z1168,Z1168⟩,⟨(R Z1976 u110 110),(R (R Z5703 u112 112) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z4042 u124 124),(R Z7593 u110 110),Z406⟩,⟨Z1343,(R Z4958 u76 76),Z1343,Z1343⟩,⟨Z2339,Z5943,Z2339,Z2339⟩,⟨Z3182,Z6721,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),(R Z4348 u107 107),(R Z7731 u94 94),(R u79 Z648 79)⟩,⟨Z1499,Z5106,Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6099,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z6845,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7107 u94 94),(R u65 Z63 65)⟩,⟨Z963,(R Z4634 u112 112),Z963,Z963⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5533,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨Z288,Z3854,(R Z7355 u40 40),Z288⟩,⟨Z1248,Z4817,Z1248,Z1248⟩,⟨Z2028,(R Z5738 u107 107),Z2028,Z2028⟩,⟨(R Z2990 u42 42),Z6599,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u76 76),Z7644,(R u65 Z450 65)⟩,⟨Z1390,(R (R Z4989 u76 76) u124 124),Z1390,Z1390⟩,⟨Z2368,Z5991,Z2368,Z2368⟩,⟨(R Z3224 u110 110),Z6747,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z691,(R Z4400 u107 107),(R Z7765 u110 110),Z691⟩,⟨Z1553,(R Z5142 u107 107),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z6885,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,Z7129,(R u65 Z126 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4696 u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1918,(R Z5574 u107 107),Z1918,Z1918⟩,⟨Z2855,(R Z6494 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7396,(R u15 Z320 15)⟩,⟨Z1287,Z4851,Z1287,Z1287⟩,⟨(R Z2107 u42 42),(R (R Z5803 u107 107) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6642 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,Z4134,(R Z7672 u40 40),Z502⟩,⟨Z1407,(R Z5011 u76 76),Z1407,Z1407⟩,⟨(R Z2477 u44 44),Z6019,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6786 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4454 u112 112),(R (R Z7827 u40 40) u110 110),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R Z5170 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u20 Z2665 20),Z6168,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R Z6971 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3557,Z7000,(R u1 Z14 1)⟩,⟨(R u15 Z760 15),Z4510,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5430,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2750,Z6286,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z7299,(R u1 Z213 1)⟩,⟨Z1142,(R Z4736 u76 76),Z1142,Z1142⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨(R u88 Z2905 88),Z6540,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4008,(R Z7571 u40 40),(R u88 Z382 88)⟩,⟨(R u18 Z1308 18),(R Z4909 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2214 u44 44),(R Z5865 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),Z6702,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4186,(R Z7710 u94 94),(R Z587 u44 44)⟩,⟨Z1464,(R (R Z5053 u76 76) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6075 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z6830 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3604,Z7058,(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4552,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u100 Z1851 100),(R Z5503 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2787,Z6404,Z2787,Z2787⟩⟩,⟨⟨Z269,Z3823,Z7341,Z269⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4759,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2001 u40 40),(R Z5707 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4052 u76 76),(R Z7615 u40 40),(R u1 Z420 1)⟩,⟨Z1366,(R Z4966 u76 76),Z1366,Z1366⟩,⟨(R Z2344 u110 110),Z5958,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3191,Z6728,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z659 79),(R Z4356 u112 112),Z7745,(R u79 Z659 79)⟩,⟨Z1506,(R Z5113 u124 124),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6110,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3326,(R Z6859 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3647,(R Z7114 u110 110),(R Z87 u82 82)⟩,⟨(R Z967 u84 84),Z4648,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z5541,Z1885,Z1885⟩,⟨(R u63 Z2820 63),Z6454,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z292 86),Z3862,Z7361,(R u86 Z292 86)⟩,⟨(R Z1260 u17 17),(R Z4824 u124 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2060,(R Z5743 u112 112),Z2060,Z2060⟩,⟨(R u106 Z3001 106),(R Z6615 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z460,(R Z4104 u76 76),Z7650,Z460⟩,⟨Z1395,(R Z4994 u76 76),Z1395,Z1395⟩,⟨(R Z2373 u42 42),Z5998,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6769,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z695,(R Z4408 u112 112),(R Z7772 u110 110),Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5146 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6144 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7134,(R u65 Z130 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4704 u124 124),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1923,(R Z5579 u124 124),Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R Z6510 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3895,Z7431,(R u79 Z340 79)⟩,⟨Z1292,(R Z4857 u124 124),Z1292,Z1292⟩,⟨(R Z2135 u107 107),Z5808,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3075,(R Z6648 u40 40),Z3075,Z3075⟩⟩,⟨⟨(R Z506 u76 76),Z4142,(R Z7684 u110 110),(R Z506 u76 76)⟩,⟨(R u20 Z1411 20),(R (R Z5025 u76 76) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2510 49),Z6027,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6806,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4470,(R Z7831 u40 40),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5182 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6243,Z2700,Z2700⟩,⟨Z3493,Z6976,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7014,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4524,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5452 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,(R Z6308 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7304,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z4740 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1963,(R Z5661 u124 124),Z1963,Z1963⟩,⟨(R u49 Z2921 49),Z6547,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4026 u107 107),(R Z7580 u94 94),(R u88 Z391 88)⟩,⟨Z1330,(R Z4916 u76 76),Z1330,Z1330⟩,⟨Z2302,(R Z5870 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3154 127),Z6707,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4318,(R (R Z7716 u40 40) u94 94),(R Z591 u44 44)⟩,⟨Z1490,Z5088,Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z6086 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R (R Z6835 u94 94) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z7070,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),Z4604,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1856 100),(R Z5519 u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u86 Z2792 86),Z6412,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3829,(R Z7345 u94 94),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4765,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2007,(R Z5721 u112 112),Z2007,Z2007⟩,⟨Z2965,(R Z6576 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4074 u76 76),(R Z7629 u110 110),(R u1 Z426 1)⟩,⟨Z1375,(R Z4974 u76 76),Z1375,Z1375⟩,⟨Z2351,Z5978,Z2351,Z2351⟩,⟨Z3197,Z6735,Z3197,Z3197⟩⟩,⟨⟨Z677,(R Z4364 u124 124),(R Z7751 u40 40),Z677⟩,⟨Z1513,Z5127,Z1513,Z1513⟩,⟨(R u113 Z2572 113),Z6122,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R Z6867 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7118 u94 94),(R u1 Z100 1)⟩,⟨(R u20 (R u18 Z974 18) 20),(R (R Z4680 u107 107) u112 112),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1896,(R Z5555 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R Z6468 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3873,(R Z7380 u40 40),(R u15 Z302 15)⟩,⟨Z1267,Z4835,Z1267,Z1267⟩,⟨(R u100 Z2068 100),(R (R Z5748 u112 112) u124 124),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u106 Z3011 106),Z6620,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4111 u76 76),(R Z7663 u110 110),(R Z481 u42 42)⟩,⟨(R u20 Z1399 20),(R Z5001 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6003 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6776,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4416 u124 124),(R Z7801 u40 40),(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5160,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6156 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z6922,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3735,(R Z7148 u110 110),(R u20 Z147 20)⟩,⟨(R u86 Z1053 86),(R Z4712 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1931,(R Z5583 u112 112),Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6520 u94 94) u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3959 u112 112),(R Z7441 u94 94),(R u79 Z346 79)⟩,⟨(R u18 Z1296 18),(R Z4874 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2170 106),(R (R Z5812 u112 112) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3092 u44 44),Z6662,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4154,(R Z7688 u94 94),(R u15 Z518 15)⟩,⟨Z1421,(R (R Z5032 u76 76) u112 112),Z1421,Z1421⟩,⟨(R u49 Z2516 49),Z6032,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),Z6812,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R Z7851 u110 110),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6250 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3510,Z6981,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7021 u40 40),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4536,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),Z5461,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2775 u22 22),Z6328,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,Z7324,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z4746 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1972 u110 110),(R Z5678 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2930 49),(R Z6556 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4034 u112 112),(R Z7586 u94 94),(R u88 Z396 88)⟩,⟨(R Z1338 u82 82),(R Z4920 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2318,Z5890,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6713,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R (R Z7727 u94 94) u110 110),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),(R Z5100 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z6092,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6840,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3620,(R Z7096 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z943 u17 17),(R Z4614 u124 124),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u100 Z1860 100),(R Z5528 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u86 Z2797 86),Z6428,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z283 86),Z3842,(R Z7350 u94 94),(R u86 Z283 86)⟩,⟨Z1236,(R Z4807 u107 107),Z1236,Z1236⟩,⟨Z2019,(R Z5728 u112 112),Z2019,Z2019⟩,⟨(R Z2986 u42 42),Z6590,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4080 u76 76),(R (R Z7639 u94 94) u110 110),(R u65 Z441 65)⟩,⟨Z1382,(R Z4978 u76 76),Z1382,Z1382⟩,⟨Z2358,(R Z5985 u94 94),Z2358,Z2358⟩,⟨Z3201,(R Z6741 u40 40),Z3201,Z3201⟩⟩,⟨⟨Z686,Z4376,Z7756,Z686⟩,⟨(R Z1522 u22 22),(R Z5136 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2595 49),(R Z6128 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,(R Z6878 u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R Z7122 u94 94),(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R (R Z4688 u107 107) u124 124),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1905,(R Z5562 u112 112),Z1905,Z1905⟩,⟨(R u127 Z2847 127),Z6482,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R Z7392 u110 110),(R u15 Z314 15)⟩,⟨Z1282,(R Z4845 u112 112),Z1282,Z1282⟩,⟨Z2095,(R Z5752 u124 124),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6631 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4118 u76 76),(R Z7667 u40 40),(R Z485 u42 42)⟩,⟨(R u20 Z1403 20),(R Z5007 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6014 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6781,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4426,(R Z7814 u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1629,Z5164,Z1629,Z1629⟩,⟨Z2647,Z6162,Z2647,Z2647⟩,⟨Z3458,Z6929,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3741,(R Z7155 u40 40),(R u100 Z180 100)⟩,⟨Z1075,(R Z4720 u112 112),Z1075,Z1075⟩,⟨Z1941,(R Z5596 u124 124),Z1941,Z1941⟩,⟨(R u88 Z2892 88),(R Z6527 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z3980,Z7450,Z364⟩,⟨Z1300,(R Z4891 u107 107),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5824 u107 107) u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3096 u44 44),Z6672,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4168 u107 107),(R (R Z7693 u94 94) u110 110),(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5044 u76 76) u107 107),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2526 113),Z6052,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R Z6818 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4494,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5190 u124 124),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2731 113),Z6260,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R Z6989 u94 94),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R Z6997 u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4504,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5427 u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u113 Z2743 113),(R Z6278 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,Z7171,(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4730 u124 124),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1951,(R Z5623 u124 124),Z1951,Z1951⟩,⟨(R u88 Z2901 88),Z6535,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3998,(R Z7473 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1305 18),(R (R Z4899 u112 112) u124 124),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2204,(R Z5861 u107 107),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z6696 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z4178,(R (R Z7705 u40 40) u94 94),Z576⟩,⟨Z1453,(R Z5050 u76 76),Z1453,Z1453⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6827,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,Z7055,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4546 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5480,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2781,Z6346,Z2781,Z2781⟩⟩,⟨⟨Z258,Z3814,(R Z7336 u40 40),Z258⟩,⟨Z1181,Z4754,Z1181,Z1181⟩,⟨Z1977,(R Z5704 u112 112),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u124 124),Z7594,(R u1 Z408 1)⟩,⟨Z1357,(R (R Z4962 u76 76) u112 112),Z1357,Z1357⟩,⟨Z2341,Z5954,Z2341,Z2341⟩,⟨Z3185,Z6723,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z656 79),Z4350,Z7739,(R u79 Z656 79)⟩,⟨Z1501,Z5110,Z1501,Z1501⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6100,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3323,Z6846,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7108,(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4636 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1867 100),(R Z5538 u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z2811 63),Z6448,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z289 86),Z3858,(R Z7358 u110 110),(R u86 Z289 86)⟩,⟨(R Z1256 u17 17),(R Z4820 u107 107),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2029,(R (R Z5739 u107 107) u112 112),Z2029,Z2029⟩,⟨(R Z2991 u42 42),Z6600,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4098 u76 76) u107 107),(R Z7645 u40 40),(R u65 Z452 65)⟩,⟨Z1392,(R Z4990 u76 76),Z1392,Z1392⟩,⟨(R Z2369 u42 42),Z5992,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3225 u94 94),Z6764,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z692,Z4402,Z7766,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5143,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z6138,Z2619,Z2619⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z7130 u40 40),(R u65 Z127 65)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1919,(R Z5576 u107 107),Z1919,Z1919⟩,⟨Z2859,(R Z6496 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3884,Z7397,(R u79 Z328 79)⟩,⟨Z1288,(R Z4853 u107 107),Z1288,Z1288⟩,⟨(R Z2108 u42 42),(R (R Z5805 u107 107) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6643 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4136,Z7677,(R u106 Z503 106)⟩,⟨(R u20 Z1408 20),(R Z5021 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2478 u40 40),Z6022,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6789 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4456 u112 112),(R (R Z7828 u40 40) u110 110),(R u15 Z731 15)⟩,⟨(R Z1655 u94 94),(R Z5178 u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u100 Z2679 100),Z6234,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,Z6972,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3559,(R Z7009 u40 40),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),Z4518,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z5441 u124 124),Z1765,Z1765⟩,⟨Z2753,Z6288,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7300 u40 40),(R u65 Z221 65)⟩,⟨Z1145,(R Z4737 u76 76),Z1145,Z1145⟩,⟨Z1957,Z5655,Z1957,Z1957⟩,⟨Z2906,(R Z6543 u40 40),Z2906,Z2906⟩⟩,⟨⟨Z383,Z4014,Z7575,Z383⟩,⟨Z1317,(R Z4910 u76 76),Z1317,Z1317⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6703,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4188,(R (R Z7712 u40 40) u94 94),(R Z588 u44 44)⟩,⟨Z1465,(R (R Z5054 u76 76) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6076 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z6831 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7061 u40 40),Z35⟩,⟨(R u20 (R u18 Z879 18) 20),Z4592,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5504 u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u86 Z2788 86),(R Z6406 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z270 u22 22),Z3826,Z7342,(R Z270 u22 22)⟩,⟨(R u88 Z1218 88),(R Z4762 u107 107),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2002 u40 40),Z5717,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4062 u76 76),(R Z7616 u40 40),(R u1 Z421 1)⟩,⟨Z1369,(R Z4968 u76 76),Z1369,Z1369⟩,⟨(R Z2345 u110 110),Z5959,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,Z6729,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4358,Z7746,(R u79 Z660 79)⟩,⟨Z1507,Z5114,Z1507,Z1507⟩,⟨(R u113 Z2568 113),Z6112,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z6861,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7115,Z88⟩,⟨Z969,(R Z4674 u107 107),Z969,Z969⟩,⟨Z1892,Z5551,Z1892,Z1892⟩,⟨(R u63 Z2821 63),Z6456,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z293 86),Z3863,(R Z7373 u110 110),(R u86 Z293 86)⟩,⟨Z1262,Z4825,Z1262,Z1262⟩,⟨(R u100 Z2062 100),(R Z5745 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u106 Z3008 106),(R Z6616 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z470,(R (R Z4106 u76 76) u112 112),Z7651,Z470⟩,⟨(R u20 Z1396 20),(R (R Z4998 u76 76) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2374 u42 42),Z5999,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6771,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z702,Z4410,(R Z7793 u110 110),Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5147,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6148,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z6919,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7135,Z139⟩,⟨(R (R Z1046 u17 17) u22 22),Z4706,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R Z2881 u24 24),(R Z6512 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3903,Z7433,(R u79 Z341 79)⟩,⟨(R u18 Z1293 18),Z4858,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5809 u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3082,(R Z6651 u40 40),Z3082,Z3082⟩⟩,⟨⟨Z512,Z4144,Z7685,Z512⟩,⟨(R u20 Z1412 20),(R Z5026 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2511 49),Z6028,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6807 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R Z7832 u40 40),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6244,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z6978 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7018 u40 40) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4530 u107 107),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1787 u36 36),Z5455,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2765,Z6310,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7306,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z4742 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1966,Z5662,Z1966,Z1966⟩,⟨(R u49 Z2926 49),Z6548,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4028 u107 107),(R (R Z7581 u40 40) u94 94),(R u88 Z393 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4917 u76 76) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2303,(R (R Z5871 u112 112) u124 124),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6708,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4322,(R (R Z7717 u40 40) u94 94),Z618⟩,⟨Z1491,Z5093,Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z6087 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z6836 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7072,(R u1 Z40 1)⟩,⟨(R u20 Z923 20),(R Z4606 u112 112),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u100 Z1857 100),Z5520,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2793,Z6416,Z2793,Z2793⟩⟩,⟨⟨Z275,Z3830,(R (R Z7346 u40 40) u94 94),Z275⟩,⟨(R u88 Z1228 88),(R Z4766 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2010,Z5722,Z2010,Z2010⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),Z7631,(R u65 Z434 65)⟩,⟨Z1376,(R (R Z4975 u76 76) u112 112),Z1376,Z1376⟩,⟨Z2352,Z5980,Z2352,Z2352⟩,⟨Z3198,Z6736,Z3198,Z3198⟩⟩,⟨⟨Z678,Z4366,(R Z7752 u40 40),Z678⟩,⟨Z1516,Z5129,Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6124,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z6868 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z7119 u94 94),(R u1 Z101 1)⟩,⟨(R u20 Z978 20),(R Z4682 u107 107),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1899,Z5556,Z1899,Z1899⟩,⟨(R u127 Z2837 127),Z6470,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3874,(R Z7381 u40 40),(R u15 Z305 15)⟩,⟨Z1268,(R Z4836 u124 124),Z1268,Z1268⟩,⟨(R u100 Z2069 100),(R Z5749 u112 112),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3013 u124 124),Z6623,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4112 u76 76),Z7664,(R Z482 u42 42)⟩,⟨Z1400,(R Z5003 u76 76),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6004 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z6777,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4418,(R Z7802 u40 40),(R (R Z720 u94 94) u110 110)⟩,⟨Z1606,(R Z5161 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z6924,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3737,Z7149,(R u20 Z153 20)⟩,⟨(R u86 Z1057 86),(R (R Z4714 u112 112) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1932,(R Z5584 u124 124),Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6521 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,(R Z3974 u76 76),(R Z7442 u94 94),Z349⟩,⟨(R u18 Z1297 18),Z4875,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2171 106),(R Z5813 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,Z6663,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R Z7689 u94 94),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5033 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),Z6038,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z6814 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4484,Z7852,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5187 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6254,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R Z6982 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7031 u110 110),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4538 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),(R Z5462 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2776 u22 22),(R Z6334 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3792,(R Z7325 u40 40),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R Z4747 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1973,Z5679,Z1973,Z1973⟩,⟨(R u49 Z2932 49),Z6558,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4036 u112 112),(R Z7587 u94 94),(R u88 Z398 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4952 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2319,Z5918,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6715,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4334,(R (R Z7728 u94 94) u110 110),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),Z5102,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z6841 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7100 u40 40),(R u1 Z44 1)⟩,⟨Z960,(R Z4616 u124 124),Z960,Z960⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5529,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u86 Z2798 86),(R Z6434 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z284,Z3847,(R Z7351 u94 94),Z284⟩,⟨Z1241,(R Z4809 u112 112),Z1241,Z1241⟩,⟨Z2024,Z5729,Z2024,Z2024⟩,⟨Z2987,Z6591,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),(R Z4086 u76 76),(R Z7640 u94 94),(R u65 Z446 65)⟩,⟨Z1387,(R Z4980 u76 76),Z1387,Z1387⟩,⟨Z2362,(R Z5986 u94 94),Z2362,Z2362⟩,⟨Z3203,(R Z6744 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z688,Z4378,Z7757,Z688⟩,⟨(R Z1524 u22 22),Z5137,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2596 49),Z6130,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,(R Z6879 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R (R Z7124 u94 94) u110 110),(R u65 Z116 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4690 u107 107),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1906,(R Z5564 u124 124),Z1906,Z1906⟩,⟨(R u127 Z2849 127),Z6490,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7393 u110 110),(R u15 Z315 15)⟩,⟨Z1283,(R Z4847 u124 124),Z1283,Z1283⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6632 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R Z4120 u76 76),(R (R Z7669 u40 40) u110 110),Z491⟩,⟨Z1404,(R (R Z5008 u76 76) u112 112),Z1404,Z1404⟩,⟨Z2470,(R Z6015 u110 110),Z2470,Z2470⟩,⟨(R u63 Z3245 63),(R Z6782 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4434,Z7815,(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R Z5166 u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,Z6163,Z2652,Z2652⟩,⟨Z3460,Z6931,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3742,(R Z7156 u40 40),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4722 u124 124),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1942,Z5599,Z1942,Z1942⟩,⟨(R u88 Z2895 88),(R Z6528 u94 94),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3990,(R Z7461 u40 40),(R Z374 u24 24)⟩,⟨Z1301,(R Z4893 u107 107),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5828 u112 112),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6690 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R Z7694 u94 94),(R u79 Z550 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5045 u76 76) u107 107) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6056,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z6819,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4496,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5191,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),Z6264,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,(R Z6991 u94 94),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34743 ok34743)
