import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s24496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6863008529720864587792) (lf 90117) (lf 90117)) (node (lf 12550791339) (lf 1135012667535753280) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 120958896275516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250203)) (node (node (lf 7453250302387237781643) (lf 7822239225953552613400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986675685277862) (lf 6789149491433807593480) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556749) (lf 107764756545596) (lf 68725718556749) (lf 68725718556749)) (lf 3260685)) (node (node (lf 117108525703317) (lf 9150485866255372320796) (lf 117108525703317) (lf 117108525703317)) (node (lf 1153027620096901280) (lf 129751768203276) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 7449976939) (lf 3195211)) (node (node (lf 121506572230797) (lf 837765193303277614) (lf 121506572230797) (lf 121506572230797)) (node (lf 5167996997) (lf 134150351650836) (lf 5167996997) (lf 5167996997)) (lf 16577880243) (lf 107214866432040))) (node (node (node (lf 4630683653) (lf 7822284257551779889168) (lf 4630683653) (lf 4630683653)) (node (lf 129754989936780) (lf 1135017065582264392) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206611) (lf 120959835799626) (lf 134705007206611) (lf 134705007206611)) (lf 141304224719085)) (node (node (lf 5301723143) (lf 8855337958876459368472) (lf 5301723143) (lf 5301723143)) (node (lf 12416639129) (lf 129751499767816) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115941660810297348) (lf 108861046964236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3162467)) (node (node (lf 1319063) (lf 7379562420672666271798) (lf 1319063) (lf 1319063)) (node (lf 59929625468997) (lf 9002956955159259398182) (lf 59929625468997) (lf 59929625468997)) (lf 16443662549) (lf 900827140743299136))) (node (node (node (lf 22541666164741) (lf 7822347307946563190800) (lf 22541666164741) (lf 22541666164741)) (node (lf 16308953267) (lf 1117010363385823308) (lf 16308953267) (lf 16308953267)) (node (lf 135254360342726) (lf 134156257230956) (lf 135254360342726) (lf 135254360342726)) (lf 2105583)) (node (node (lf 720655664502898824) (lf 9298275989428408090648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 846779546229620890) (lf 107761266884616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7047274535) (lf 134153707094086) (lf 7047274535) (lf 7047274535)) (lf 3277107)) (node (node (lf 720660063086346376) (lf 102259682132008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8486466157489704943750) (lf 7231889370199221420052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194347) (lf 3309941)) (node (node (lf 532513) (lf 864793388137316410) (lf 532513) (lf 532513)) (node (lf 7583948877) (lf 103365502009386) (lf 7583948877) (lf 7583948877)) (lf 16577880247) (lf 5756068777307456864272))) (node (node (node (lf 1006739467) (lf 9297861658262689251352) (lf 1006739467) (lf 1006739467)) (node (lf 2007225) (lf 6124949611188743929864) (lf 2007225) (lf 2007225)) (node (lf 1126020867820241050) (lf 8117450199120411656248) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249050865)) (node (node (lf 14161240211) (lf 7379535384781250838556) (lf 14161240211) (lf 14161240211)) (node (lf 1581245) (lf 8707854069482969071624) (lf 1581245) (lf 1581245)) (lf 62129454227497) (lf 3440961)) (node (node (lf 14698373275) (lf 1117002666804314152) (lf 14698373275) (lf 14698373275)) (node (lf 127556839325892) (lf 7231952420594004721684) (lf 127556839325892) (lf 127556839325892)) (lf 1153054011731837160) (lf 3441023)) (node (node (lf 127005875298439) (lf 9298113878533520130106) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716463577138528272) (lf 129754318340146) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 141303956185273) (lf 7822122127965194256400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404794865009737744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 7896161332227578953792) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 108864805060676) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 9887797105876965343236) (lf 7084387477402337886232) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 6936741458422261956616) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 9002893916859104002108) (lf 139103053717661) (lf 139103053717661)) (lf 3227925)) (node (node (lf 1677910035) (lf 963856087936237596) (lf 1677910035) (lf 1677910035)) (node (lf 565315) (lf 7453313345080875483148) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3162451)) (node (node (lf 121506840682637) (lf 9150449847353957941294) (lf 121506840682637) (lf 121506840682637)) (node (lf 51132458688581) (lf 103365233573926) (lf 51132458688581) (lf 51132458688581)) (lf 9224480056519836713138) (lf 113262784528424))) (node (node (node (lf 4765048839) (lf 900799095412162576) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9150539933640156676168) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 120960372670546) (lf 134704470319253) (lf 134704470319253)) (lf 9445872513900345131228)) (node (node (lf 11745239183) (lf 954846689524023320) (lf 11745239183) (lf 11745239183)) (node (lf 12953526425) (lf 101164197019656) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 120959433146436) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 31337759285257) (lf 95662612267048) (lf 31337759285257) (lf 31337759285257)) (node (lf 14228693186) (lf 120955675049996) (lf 14228693186) (lf 14228693186)) (lf 13429788191944845590604) (lf 3342691)) (node (node (lf 1237135) (lf 9150449851752004452406) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 8707908129171172032550) (lf 1695823) (lf 1695823)) (lf 16980549845) (lf 1080971125838446656))) (node (node (node (lf 40134926082057) (lf 8043735258429244735504) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945163411) (lf 1117024657037197388) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108003719927611542) (lf 107764085456946) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754267586798)) (node (node (lf 87970662154376) (lf 900805692213231644) (lf 87970662154376) (lf 87970662154376)) (node (lf 1126002723126591642) (lf 9002893888271801679880) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6912794663) (lf 134153975529546) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 828750302635262088) (lf 1135009369000722472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 40136939708425) (lf 103364025614356) (lf 40136939708425) (lf 40136939708425)) (lf 16040943823) (lf 3424633)) (node (node (lf 10805780625) (lf 9150449853951027707962) (lf 10805780625) (lf 10805780625)) (node (lf 925775) (lf 127554758180906) (lf 925775) (lf 925775)) (lf 9150697582724241866934) (lf 7379382255796850196496))) (node (node (node (lf 2885902347) (lf 900803493189976088) (lf 2885902347) (lf 2885902347)) (node (lf 2007189) (lf 7453115184498247565320) (lf 2007189) (lf 2007189)) (node (lf 6241869909) (lf 111063023042616) (lf 6241869909) (lf 6241869909)) (lf 17248952513)) (node (node (lf 15944596496403) (lf 9150422815860589019164) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980123837) (lf 81373255860236) (lf 16980123837) (lf 16980123837)) (lf 62129453998121) (lf 3547567)) (node (node (lf 33537051025429) (lf 131948912148520) (lf 33537051025429) (lf 33537051025429)) (node (lf 127556839325832) (lf 9002839851673342902292) (lf 127556839325832) (lf 127556839325832)) (lf 140753663541480) (lf 107212048007184)) (node (node (lf 126456052375686) (lf 900825483691229248) (lf 126456052375686) (lf 126456052375686)) (node (lf 102158438002440724053245970) (lf 108863999754296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1121531563521933496) (lf 9297861653864642740240)))) (node (node (node (node (lf 1204363) (lf 837748700628860944) (lf 1204363) (lf 1204363)) (node (lf 1400973) (lf 9298140903429819285568) (lf 1400973) (lf 1400973)) (node (lf 64327135158341) (lf 120959433146436) (lf 64327135158341) (lf 64327135158341)) (lf 68727329366109)) (node (node (lf 9731940491) (lf 7379562404179991855128) (lf 9731940491) (lf 9731940491)) (node (lf 31339772715033) (lf 8707628889501600137224) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944732) (lf 8707773033276978577468) (lf 138553297944732) (lf 138553297944732)) (lf 3375385)) (node (node (lf 5838921751) (lf 1134992876326453276) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 8707691942095406694412) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 3359067)) (node (node (lf 8117414157133615939724) (lf 954858784151928878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 51132458688525) (lf 120957419880486) (lf 51132458688525) (lf 51132458688525)) (lf 13724918087124272316500) (lf 878301994572759086))) (node (node (node (lf 13355786375) (lf 9150485859658302554128) (lf 13355786375) (lf 13355786375)) (node (lf 130853629149326) (lf 1080977167783411788) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364932) (lf 1900648) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9335178535360133824700)) (node (node (lf 11745222791) (lf 1116976278525280280) (lf 11745222791) (lf 11745222791)) (node (lf 1116998273120780440) (lf 103363220307976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 8707854102468317904964) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 10330428900450345598984) (lf 100060658843688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 118211393167559) (lf 8707908114877520871436) (lf 118211393167559) (lf 118211393167559)) (lf 16980484331) (lf 3260781)) (node (node (lf 2214830097) (lf 8855337975369133785142) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 107763548586026) (lf 113813078204559) (lf 113813078204559)) (lf 8121147447) (lf 954873085252239432))) (node (node (node (lf 110511187370119) (lf 9298140877041540218896) (lf 110511187370119) (lf 110511187370119)) (node (lf 1548467) (lf 9298113889528636407886) (lf 1548467) (lf 1548467)) (node (lf 12765696388745191374874) (lf 134152364916786) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658067521)) (node (node (lf 5570453523) (lf 981870486713860124) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 8707773004689676255240) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 134154512400466) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 10537361555) (lf 954868679756480552) (lf 10537361555) (lf 10537361555)) (node (lf 7047028805) (lf 1212436) (lf 7047028805) (lf 7047028805)) (lf 16040714415) (lf 3187075)) (node (node (lf 352291) (lf 9150485882748046737466) (lf 352291) (lf 352291)) (node (lf 7583932489) (lf 9003074050948594499626) (lf 7583932489) (lf 7583932489)) (lf 13872528070710259515448) (lf 9150269686876188377104))) (node (node (node (lf 10403029131) (lf 1080947480969150488) (lf 10403029131) (lf 10403029131)) (node (lf 11437512781245968597014) (lf 8559919828922833928200) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398294557) (lf 127555697705016) (lf 51133398294557) (lf 51133398294557)) (lf 3219847)) (node (node (lf 10182981046450943836164) (lf 7822284264148849655836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091037) (lf 93467883945996) (lf 16980091037) (lf 16980091037)) (lf 132506789404873) (lf 3260741)) (node (node (lf 51131384569877) (lf 1080980466318344232) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 9002857866071852417044) (lf 129207314800843) (lf 129207314800843)) (lf 7852679219) (lf 900827138058944536)) (node (node (lf 57728185999369) (lf 9150485886046581620800) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211795902611) (lf 120958627840056) (lf 118211795902611) (lf 118211795902611)) (lf 8389615675) (lf 900799095143464976)))) (node (node (node (node (lf 1409359877) (lf 9297996761853464100880) (lf 1409359877) (lf 1409359877)) (node (lf 1548429) (lf 927851479636213832) (lf 1548429) (lf 1548429)) (node (lf 51132995510293) (lf 1622086) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672121417788)) (node (node (lf 1171471) (lf 8855301930079440338968) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 107761266884616) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 129754989428796) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 14429659287) (lf 8855392004271011168284) (lf 14429659287) (lf 14429659287)) (node (lf 46734412161093) (lf 107761535320076) (lf 46734412161093) (lf 46734412161093)) (lf 15772246187) (lf 3440993)) (node (node (lf 221207) (lf 9150539919346505515054) (lf 221207) (lf 221207)) (node (lf 5167947789) (lf 7231970444888118886438) (lf 5167947789) (lf 5167947789)) (lf 136905641320661) (lf 1116999922186387510))) (node (node (node (lf 13355901063) (lf 981863889644388368) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 981901273039798348) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653250196) (lf 129757136912476) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 974959)) (node (node (lf 1140957193) (lf 8855392002071987912728) (lf 1140957193) (lf 1140957193)) (node (lf 67623924949035) (lf 9002857859474782650376) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 111063962566726) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 88520954912905) (lf 1116992771199516712) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489772093634) (lf 91269397528596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584211051) (lf 3539313)) (node (node (lf 4362346521) (lf 1116992771199696950) (lf 4362346521) (lf 4362346521)) (node (lf 130855776862350) (lf 127554758180906) (lf 130855776862350) (lf 130855776862350)) (lf 16712130791) (lf 138551552344140))) (node (node (node (lf 109960827576454) (lf 7084252369413516525592) (lf 109960827576454) (lf 109960827576454)) (node (lf 16443138197) (lf 9150666041026793046100) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 8707709980683172020280) (lf 121510733373595) (lf 121510733373595)) (lf 1056881)) (node (node (lf 14161191059) (lf 783712102170083356) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 120955406614536) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 129757942218856) (lf 16577781927) (lf 16577781927)) (lf 3326269)) (node (node (lf 12550627475) (lf 109956263641128) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147973) (lf 134150351650836) (lf 128106595147973) (lf 128106595147973)) (lf 7584194665) (lf 3539325)) (node (node (lf 56628540137479) (lf 963872580610654266) (lf 56628540137479) (lf 56628540137479)) (node (lf 925769) (lf 115460666966066) (lf 925769) (lf 925769)) (lf 136905775554793) (lf 6862891436130552741904))) (node (node (node (lf 13624270987) (lf 6863008534118911098904) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 7231790284410349322248) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 9003002001051137835064) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 117108257235091) (lf 9298023790048298139676) (lf 117108257235091) (lf 117108257235091)) (node (lf 1441222253865304096) (lf 111060070252556) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 131957033582792) (lf 3211591)) (node (node (lf 85837127663781805736280076) (lf 1080983764853276712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 8707754996888236507156) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846332147) (lf 900827138327379996)) (node (node (lf 1333122668064743432) (lf 963875879145537600) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361377491) (lf 107764756545596) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003) (lf 1116971880478474256))))) (node (node (node (node (node (lf 155653) (lf 7084369458605781860368) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 7822347334334842257472) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 127555966140476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846250171)) (node (node (lf 1155085) (lf 8855256894083166552088) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 91268592222216) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103053766869) (lf 8117450201319434911804) (lf 139103053766869) (lf 139103053766869)) (lf 3293453)) (node (node (lf 14295441557) (lf 9298059818845317169180) (lf 14295441557) (lf 14295441557)) (node (lf 140750441906336) (lf 134149814779916) (lf 140750441906336) (lf 140750441906336)) (lf 7315742795) (lf 3244363)) (node (node (lf 88521223348365) (lf 9150422825756193669166) (lf 88521223348365) (lf 88521223348365)) (node (lf 6241755211) (lf 9003074038853966594068) (lf 6241755211) (lf 6241755211)) (lf 16846315731) (lf 107215269134376))) (node (node (node (lf 1105927) (lf 8855301925681393827856) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7822347338732888768584) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 129755928952906) (lf 121510330785941) (lf 121510330785941)) (lf 141304224719069)) (node (node (lf 5301985295) (lf 9150485864056349065240) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 134149546344456) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9002902928456405270596) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 14429905047) (lf 9150666010240467468316) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943859833552900) (lf 111060070252556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13429788193594314408036) (lf 3228003)) (node (node (lf 1319055) (lf 864791189114060854) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 120957419880486) (lf 51132458639373) (lf 51132458639373)) (lf 139104933028053) (lf 105558217089088))) (node (node (node (lf 22541666230281) (lf 8855364976076177129488) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824083) (lf 1135024762163740748) (lf 12550824083) (lf 12550824083)) (node (lf 118211594469526) (lf 7231970451485188653106) (lf 118211594469526) (lf 118211594469526)) (lf 2056439)) (node (node (lf 79724123619464) (lf 819740897712603164) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126003273486450858) (lf 8117450172732132589576) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7449927751) (lf 120959835799626) (lf 7449927751) (lf 7449927751)) (lf 3309875)) (node (node (lf 828750302635278484) (lf 927843783054671912) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1646665) (lf 8707628896098669903892) (lf 1646665) (lf 1646665)) (lf 16175194343) (lf 3342709)) (node (node (lf 10805813401) (lf 7600923351756606799930) (lf 10805813401) (lf 10805813401)) (node (lf 5302231057) (lf 107763548586026) (lf 5302231057) (lf 5302231057)) (lf 16577781975) (lf 684626310882066448))) (node (node (node (lf 2885787659) (lf 819738698689347608) (lf 2885787659) (lf 2885787659)) (node (lf 16443187349) (lf 6789032397843495747592) (lf 16443187349) (lf 16443187349)) (node (lf 1126020867820175514) (lf 8707746009480191049784) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 17249050817)) (node (node (lf 14161436819) (lf 837755297698627612) (lf 14161436819) (lf 14161436819)) (node (lf 12953559197) (lf 9003001974662858768392) (lf 12953559197) (lf 12953559197)) (lf 66527500738601) (lf 3473729)) (node (node (lf 8043618171440365453450) (lf 1135017065582231592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514207752328) (lf 101165002326036) (lf 110514207752328) (lf 110514207752328)) (lf 1153054011731837160) (lf 3506559)) (node (node (lf 100067236438150) (lf 8855419042361449857082) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 134152364916786) (lf 1728595) (lf 1728595)) (lf 1153058410315284712) (lf 7895909104260166680592)))) (node (node (node (node (lf 1138823) (lf 9297978747454954586128) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 8855392024062220468288) (lf 15771984011) (lf 15771984011)) (node (lf 51132995625029) (lf 111063828348996) (lf 51132995625029) (lf 51132995625029)) (lf 68727732084845)) (node (node (lf 9887797112474236461066) (lf 7379535382582227583000) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558569) (lf 7231889363602151653384) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944788) (lf 108864268189756) (lf 138553297944788) (lf 138553297944788)) (lf 3277077)) (node (node (lf 1677910023) (lf 981870486714155036) (lf 1677910023) (lf 1677910023)) (node (lf 581699) (lf 101164465455116) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3277139)) (node (node (lf 121506572181645) (lf 900815588086579246) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710789) (lf 107763280150566) (lf 59928551710789) (lf 59928551710789)) (lf 2007157) (lf 116561319460904))) (node (node (node (lf 9597689991) (lf 7600959357463881646096) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 9150666034429723279432) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 127557442535506) (lf 134705007206597) (lf 134705007206597)) (lf 9445872513900345131196)) (node (node (lf 13892722831) (lf 963853888912982040) (lf 13892722831) (lf 13892722831)) (node (lf 16711688377) (lf 8560117987306438590472) (lf 16711688377) (lf 16711688377)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 3424553)) (node (node (lf 10330320810210796666888) (lf 837769590141796392) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 13429788193594314358860) (lf 3211625)) (node (node (lf 87971266216078) (lf 9298023804341949300790) (lf 87971266216078) (lf 87971266216078)) (node (lf 5302214727) (lf 97867943788586) (lf 5302214727) (lf 5302214727)) (lf 1135043461982863572) (lf 1116999922857476160))) (node (node (node (lf 79791760605864921497911300) (lf 8855391997673941401616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089973376620322962) (lf 1135039055815114828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 8707746006181656166450) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 1204243) (lf 85767007567900) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 120960372670546) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 1269787) (lf 900825483422728232) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 107762072190996) (lf 7047028807) (lf 7047028807)) (lf 16040943791) (lf 3449251)) (node (node (lf 12953329817) (lf 9298023806540972556346) (lf 12953329817) (lf 12953329817)) (node (lf 647185) (lf 129753781469226) (lf 647185) (lf 647185)) (lf 2039929) (lf 684626313297985552))) (node (node (node (lf 5033517067) (lf 83567984312344) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520901268) (lf 7748263089678137262088) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241869901) (lf 8707773031077955321912) (lf 6241869901) (lf 6241869901)) (lf 1157563659344281792)) (node (node (lf 46731190542357) (lf 7379562406379015110684) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472861) (lf 6789149493632830849036) (lf 139101174472861) (lf 139101174472861)) (lf 66527500509225) (lf 3178821)) (node (node (lf 33537319477269) (lf 136347495530536) (lf 33537319477269) (lf 33537319477269)) (node (lf 127556839309448) (lf 7231970434992514236436) (lf 127556839309448) (lf 127556839309448)) (lf 140753663525096) (lf 927848735286345744)) (node (node (lf 31338833174537) (lf 7600959383852160712768) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 111063023042616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1153058410315186360) (lf 819734300642836496)))) (node (node (node (node (lf 1597579) (lf 7822257235954015617040) (lf 1597579) (lf 1597579)) (node (lf 1941675) (lf 9150666030031676768320) (lf 1941675) (lf 1941675)) (node (lf 46734814781461) (lf 127556503011396) (lf 46734814781461) (lf 46734814781461)) (lf 68727329366077)) (node (node (lf 10537246859) (lf 864774696439644184) (lf 10537246859) (lf 10537246859)) (node (lf 66524279136297) (lf 97865662087176) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297895580) (lf 115461338054716) (lf 138553297895580) (lf 138553297895580)) (lf 3424537)) (node (node (lf 10268893331) (lf 8855364982673246896156) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 7231970430594467725324) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 1080959575597350958) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551710733) (lf 127554489745446) (lf 59928551710733) (lf 59928551710733)) (lf 13724936101522781798484) (lf 878304193596047406))) (node (node (node (lf 11208351879) (lf 9298059812248247402512) (lf 11208351879) (lf 11208351879)) (node (lf 130853629116558) (lf 1117005965339246668) (lf 130853629116558) (lf 130853629116558)) (node (lf 990909030104334484) (lf 1933420) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872510601273245884)) (node (node (lf 13892706439) (lf 1134990677303197720) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 8117414143935113560072) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 8707908145663846449220) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 10330428900450345582600) (lf 927841584031383592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 127007486189767) (lf 91269397528596) (lf 127007486189767) (lf 127007486189767)) (lf 16980517101) (lf 3342701)) (node (node (lf 4362346525) (lf 9150485880549023481910) (lf 4362346525) (lf 4362346525)) (node (lf 130855776895174) (lf 115460130095146) (lf 130855776895174) (lf 130855776895174)) (lf 7986798647) (lf 113262784528460))) (node (node (node (lf 110511187435657) (lf 9150666003643397701648) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685041813) (lf 9150666037728258162766) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439179) (lf 9003074055346641010738) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 10134659219) (lf 1080949679992406044) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 115457848393736) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 127558113624156) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 10537361547) (lf 1080969471201902632) (lf 10537361547) (lf 10537361547)) (node (lf 4899512329) (lf 120956211920916) (lf 4899512329) (lf 4899512329)) (lf 8855513644349823500462) (lf 3219847)) (node (node (lf 417827) (lf 9298059835337991585850) (lf 417827) (lf 417827)) (node (lf 925773) (lf 101167015591986) (lf 925773) (lf 925773)) (lf 13872496543863466164280) (lf 9297843639466133225488))) (node (node (node (lf 11476770955) (lf 1116976278524985368) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 8707493781512778776584) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 129754720993336) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 10182981046451145187332) (lf 8043645193033766928412) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091037) (lf 101164465455116) (lf 16980091037) (lf 16980091037)) (lf 136904835915977) (lf 3293509)) (node (node (lf 51131384569869) (lf 1117009263874179112) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416439435) (lf 107762072190996) (lf 120410416439435) (lf 120410416439435)) (lf 8255332435) (lf 927848735823216664)) (node (node (lf 1333096278779019272) (lf 9298059838636526469184) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605361361107) (lf 127555697705016) (lf 133605361361107) (lf 133605361361107)) (lf 8255135803) (lf 79169937801232)))) (node (node (node (node (lf 4630585349) (lf 7379562399781945344016) (lf 4630585349) (lf 4630585349)) (node (lf 1941693) (lf 954873077803089992) (lf 1941693) (lf 1941693)) (node (lf 64327672045589) (lf 120959567364166) (lf 64327672045589) (lf 64327672045589)) (lf 139105067245805)) (node (node (lf 3154255887) (lf 9150449835259330035736) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 1114120) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 134153036005436) (lf 876647) (lf 876647)) (lf 3440925)) (node (node (lf 12282159251) (lf 9298113862040845713436) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943860034904130) (lf 8117450174931155845132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9224444023324234301610) (lf 3490145)) (node (node (lf 188431) (lf 7084387493895012302902) (lf 188431) (lf 188431)) (node (lf 7315628109) (lf 103365233573926) (lf 7315628109) (lf 7315628109)) (lf 16712114419) (lf 900827140340645946))) (node (node (node (lf 13356032135) (lf 1080943082922934288) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 1080980466318344268) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1540278906820018198) (lf 134155183489116) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1720445434587955310)) (node (node (lf 79724190736521) (lf 9150539907251877609496) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104750433446281242) (lf 7305793433487435923464) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7852564549) (lf 115462009143366) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 101715094446217) (lf 1135007169977434152) (lf 101715094446217) (lf 101715094446217)) (node (lf 7896134315035445444742) (lf 8707610881700160389140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584211047) (lf 3178869)) (node (node (lf 270361) (lf 9150539923744552026166) (lf 270361) (lf 270361)) (node (lf 1071970524325265550) (lf 134151828045866) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130775) (lf 1080977173353726030))) (node (node (node (lf 109961364447366) (lf 7379400274593406222360) (lf 109961364447366) (lf 109961364447366)) (node (lf 1548473) (lf 9298239993616737894484) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 9002857885863061717048) (lf 120410684874907) (lf 120410684874907)) (lf 8657969217)) (node (node (lf 12013723795) (lf 7084369465202851627036) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472891) (lf 127552476479496) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 134155988795496) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 14698111123) (lf 927851479636181032) (lf 14698111123) (lf 14698111123)) (node (lf 110514274869385) (lf 7231925398996240449556) (lf 110514274869385) (lf 110514274869385)) (lf 13577380161132323242088) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 1080966172667117626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 598033) (lf 1458226) (lf 598033) (lf 598033)) (lf 136905775456441) (lf 7084252365015470014480))) (node (node (node (lf 11476885643) (lf 7084369463003828371480) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 7748299118475156291592) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 9003074058645175894072) (lf 8389369933) (lf 8389369933)) (lf 3457291)) (node (node (lf 10537312403) (lf 900805692481929244) (lf 10537312403) (lf 10537312403)) (node (lf 1441222253865271328) (lf 1146892) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 136355080093896) (lf 3260743)) (node (node (lf 86322065875085) (lf 1117024657037197352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 115458653700116) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662547) (lf 107212853313564)) (node (node (lf 1400875) (lf 981890277923455040) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 111063291478076) (lf 120410953375891) (lf 120410953375891)) (lf 16980598971) (lf 1134986279256391696))))) (node (node (node (node (node (lf 155659) (lf 7379517363785671557136) (lf 155659) (lf 155659)) (node (lf 15772016811) (lf 8855365002464456196160) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 129754989428796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846119099)) (node (node (lf 42333143965709) (lf 9150404799263056248856) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107986675685179542) (lf 8707610875103090622472) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733455517) (lf 8560172059089269456956) (lf 121510733455517) (lf 121510733455517)) (lf 3326221)) (node (node (lf 14295474325) (lf 927827290380402716) (lf 14295474325) (lf 14295474325)) (node (lf 140750441873568) (lf 7231925394598193938444) (lf 140750441873568) (lf 140750441873568)) (lf 7315742763) (lf 3293515)) (node (node (lf 103914654638229) (lf 864786791067549742) (lf 103914654638229) (lf 103914654638229)) (node (lf 7315497035) (lf 97867675353126) (lf 7315497035) (lf 7315497035)) (lf 16846315699) (lf 109964249595944))) (node (node (node (lf 2617319431) (lf 9150449830861283524624) (lf 2617319431) (lf 2617319431)) (node (lf 1360147563759878158) (lf 8855365006862502707272) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 134704470319301) (lf 134153975529546) (lf 134704470319301) (lf 134704470319301)) (lf 141304224653533)) (node (node (lf 9731956875) (lf 9298059816646293913624) (lf 9731956875) (lf 9731956875)) (node (lf 106115288719513) (lf 7231925392399170682888) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 111063828348996) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 1253401) (lf 9298239962830412316700) (lf 1253401) (lf 1253401)) (node (lf 116561655931074) (lf 8117477196528920117260) (lf 116561655931074) (lf 116561655931074)) (lf 13429734148749317144652) (lf 3260771)) (node (node (lf 1269911) (lf 7822284278442500816950) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 127554489745446) (lf 59928551661581) (lf 59928551661581)) (lf 16980582645) (lf 107215269232704))) (node (node (node (lf 40133852274697) (lf 9150512881256066826256) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308986035) (lf 1080983764853276748) (lf 16308986035) (lf 16308986035)) (node (lf 135254360342678) (lf 103366038880306) (lf 135254360342678) (lf 135254360342678)) (lf 2056431)) (node (node (lf 87970662170764) (lf 837755296490520604) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126003273486450842) (lf 8560172030501967134728) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449927719) (lf 127556905664586) (lf 7449927719) (lf 7449927719)) (lf 3326259)) (node (node (lf 828746454143238280) (lf 1080966172666970152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4899528773) (lf 97866467393556) (lf 4899528773) (lf 4899528773)) (lf 16175194319) (lf 3252619)) (node (node (lf 10805813393) (lf 7822284280641524072506) (lf 10805813393) (lf 10805813393)) (node (lf 647241) (lf 8707746001783609655338) (lf 647241) (lf 647241)) (lf 16577781943) (lf 6715299469142098378768))) (node (node (node (lf 5033271307) (lf 837753097467265048) (lf 5033271307) (lf 5033271307)) (node (lf 1548437) (lf 6936606350433440595976) (lf 1548437) (lf 1548437)) (node (lf 1126020317460381850) (lf 9002893914660080746552) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 7822257242551085383708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 8707908112678497615880) (lf 16980123837) (lf 16980123837)) (lf 66528037642313) (lf 3506497)) (node (node (lf 1286173) (lf 113254932774952) (lf 1286173) (lf 1286173)) (node (lf 1044945627757707400) (lf 8117396136133673811988) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507124990184) (lf 116561319460899)) (node (node (lf 126456052433063) (lf 9298239979323086733370) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033618231379) (lf 103366441533496) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812360888) (lf 8855139796094808195088)))) (node (node (node (node (lf 1204359) (lf 7084387473004291375120) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422538) (lf 9150539929242110165056) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045651) (lf 115461874925636) (lf 64327672045651) (lf 64327672045651)) (lf 70926889558125)) (node (node (lf 9887797112474035109892) (lf 837753098675372056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558553) (lf 93467615510536) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510666338460) (lf 111063291478076) (lf 121510666338460) (lf 121510666338460)) (lf 3293461)) (node (node (lf 3691192343) (lf 1080949679992700956) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 8117396131735627300876) (lf 614467) (lf 614467)) (lf 15906726091) (lf 3359063)) (node (node (lf 6936696433977169445004) (lf 7822320302841473335342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 115459861659686) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867093) (lf 136352529055784))) (node (node (node (lf 10134560903) (lf 7822320286348798918672) (lf 10134560903) (lf 10134560903)) (node (lf 96218677297294) (lf 954876376337989708) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330671253) (lf 134154512400466) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345000124)) (node (node (lf 11745222795) (lf 981868287690899480) (lf 11745222795) (lf 11745222795)) (node (lf 16711622809) (lf 7231970428395444469768) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 129755526299716) (lf 1990851) (lf 1990851)) (lf 3457321)) (node (node (lf 10330428900450345598996) (lf 864791188308672552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 47834057990151) (lf 129751768203276) (lf 47834057990151) (lf 47834057990151)) (lf 139104396091627) (lf 3178861)) (node (node (lf 1318945) (lf 900819986133090358) (lf 1318945) (lf 1318945)) (node (lf 5302181903) (lf 101166478721066) (lf 5302181903) (lf 5302181903)) (lf 2023543) (lf 109964249628744))) (node (node (node (lf 84122371432583) (lf 9150539902853831098384) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685090995) (lf 1135043453861691468) (lf 12685090995) (lf 12685090995)) (node (lf 51133398278219) (lf 127555295051826) (lf 51133398278219) (lf 51133398278219)) (lf 8658067577)) (node (node (lf 3422724115) (lf 927827290380107804) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 8560181037701221892104) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 127557442535506) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 3959660571) (lf 105558217064488) (lf 3959660571) (lf 3959660571)) (node (lf 4899528713) (lf 111060607123476) (lf 4899528713) (lf 4899528713)) (lf 16040911055) (lf 3506553)) (node (node (lf 12953329809) (lf 900822185156345914) (lf 12953329809) (lf 12953329809)) (node (lf 7583948817) (lf 134151828045866) (lf 7583948817) (lf 7583948817)) (lf 66528306077753) (lf 7822104113566684741648))) (node (node (node (lf 80396297311661228071944203) (lf 927825091356852248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1499191) (lf 76974940848136) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 115461069619256) (lf 8389369947) (lf 8389369947)) (lf 3162371)) (node (node (lf 10182981046451145187346) (lf 864776895462899740) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1548445) (lf 91268860657676) (lf 1548445) (lf 1548445)) (lf 108807456308923179341512744) (lf 3195205)) (node (node (lf 33537050976269) (lf 138546787221544) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291179273090748661770) (lf 103364025614356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1990771) (lf 107212584583192)) (node (node (lf 57728185999399) (lf 7822320312737077985344) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953392339) (lf 115461069619256) (lf 120410953392339) (lf 120410953392339)) (lf 1153058410180968632) (lf 837748699420753936)))) (node (node (node (node (lf 1597587) (lf 8855274904083629555728) (lf 1597587) (lf 1597587)) (node (lf 12684976269) (lf 9298239982621621616704) (lf 12684976269) (lf 12684976269)) (node (lf 64327135158293) (lf 129755526299716) (lf 64327135158293) (lf 64327135158293)) (lf 68727329235005)) (node (node (lf 10537279629) (lf 7600923333064909127704) (lf 10537279629) (lf 10537279629)) (node (lf 66524279136281) (lf 101164197019656) (lf 66524279136281) (lf 66524279136281)) (node (lf 193522637176864) (lf 120958896275516) (lf 193522637176864) (lf 193522637176864)) (lf 3490073)) (node (node (lf 10268893319) (lf 9298086840443081441308) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 103363488743436) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 7822347324439237607470) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6241755205) (lf 134151559610406) (lf 6241755205) (lf 6241755205)) (lf 13724936103172250566740) (lf 927848737299611694))) (node (node (node (lf 13355835527) (lf 927820693310636048) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1135020364117164108) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1998964) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1056887)) (node (node (lf 13892968591) (lf 8855364980474223640600) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 8560136001704948105224) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 9003056050843736145988) (lf 7047258181) (lf 7047258181)) (lf 3260715)) (node (node (lf 84122774184073) (lf 954863182198259752) (lf 84122774184073) (lf 84122774184073)) (node (lf 113812943986823) (lf 7231871355800711905300) (lf 113812943986823) (lf 113812943986823)) (lf 138554573168874) (lf 3285391)) (node (node (lf 270365) (lf 927841584031563830) (lf 270365) (lf 270365)) (node (lf 113813011087502) (lf 1392682) (lf 113813011087502) (lf 113813011087502)) (lf 7986667575) (lf 116561319460940))) (node (node (node (lf 83572548509830) (lf 9298239956233342550032) (lf 83572548509830) (lf 83572548509830)) (node (lf 1466517) (lf 9298239990318203011150) (lf 1466517) (lf 1466517)) (node (lf 138003542139091) (lf 103366441533496) (lf 138003542139091) (lf 138003542139091)) (lf 1056889)) (node (node (lf 10403094675) (lf 1116978477548240924) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656064114716) (lf 8707809033486695284744) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911015) (lf 129757136912476) (lf 16040911015) (lf 16040911015)) (lf 3178813)) (node (node (lf 12550643867) (lf 1116998268757737512) (lf 12550643867) (lf 12550643867)) (node (lf 57729259970569) (lf 127553281785876) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 3391869)) (node (node (lf 1368103) (lf 927843783054819386) (lf 1368103) (lf 1368103)) (node (lf 630801) (lf 103366038880306) (lf 630801) (lf 630801)) (lf 13872528070710259417144) (lf 702640709391581200))) (node (node (node (lf 13624254603) (lf 1134990677302902808) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 81372987424776) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 134152767569976) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 86321931657363) (lf 8855301932278463594524) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581121) (lf 103363488743436) (lf 1581121) (lf 1581121)) (lf 136905372803273) (lf 3342661)) (node (node (lf 85837127537679366701088780) (lf 1135023662652096552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509461643) (lf 8707745989688981749780) (lf 129206509461643) (lf 129206509461643)) (lf 7718199347) (lf 1116999920173121560)) (node (node (lf 1333122668064743462) (lf 927847081589702720) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120410819158163) (lf 129754720993336) (lf 120410819158163) (lf 120410819158163)) (lf 16980599027) (lf 927820693310341136)))) (node (node (node (node (lf 1409392645) (lf 864770298393133072) (lf 1409392645) (lf 1409392645)) (node (lf 1941645) (lf 1080973869248512072) (lf 1941645) (lf 1941645)) (node (lf 64327135043605) (lf 127556637229126) (lf 64327135043605) (lf 64327135043605)) (lf 139105067245789)) (node (node (lf 5301723147) (lf 9298023787849274884120) (lf 5301723147) (lf 5301723147)) (node (lf 66524279021593) (lf 120955406614536) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 8707854098070271393852) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 14429642899) (lf 8855401011470265925660) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 8560172032700990390284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 3514795)) (node (node (lf 1288047087359016974) (lf 837769591349788726) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 6241755149) (lf 7748515307749944885286) (lf 6241755149) (lf 6241755149)) (lf 139104664576213) (lf 107214866579514))) (node (node (node (lf 7305658333200028598407) (lf 1116971880478769168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 1117009263874179148) (lf 12550856883) (lf 12550856883)) (node (lf 1540295949585891350) (lf 129757942218856) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2105595)) (node (node (lf 88520417976457) (lf 9298140881439586730008) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104750433446215706) (lf 7453367386077380771848) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892455) (lf 127556637229126) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 101715631349897) (lf 864793387331960872) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 9002758786880050085908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584210991) (lf 3228021)) (node (node (lf 4362346513) (lf 9298276005921082507318) (lf 4362346513) (lf 4362346513)) (node (lf 5302231113) (lf 8707664936990316838954) (lf 5302231113) (lf 5302231113)) (lf 16712130743) (lf 1135020368882270286))) (node (node (node (lf 109961364504713) (lf 702645109854011416) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685090965) (lf 9298276025712291807322) (lf 12685090965) (lf 12685090965)) (node (lf 1126020867820241098) (lf 7453367412465659838520) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056833)) (node (node (lf 14161207443) (lf 819740899189112860) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 129751499767816) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266164902) (lf 134156257230956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 12550627467) (lf 954873077803057192) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 8707664924895688933396) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107241) (lf 3383707)) (node (node (lf 100617059360903) (lf 1116994970222952506) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583899665) (lf 120958225186866) (lf 7583899665) (lf 7583899665)) (lf 141303956283625) (lf 7379400270195359711248))) (node (node (node (lf 13624369291) (lf 7379517368183718068248) (lf 13624369291) (lf 13624369291)) (node (lf 135801968320663) (lf 8117233999950018412552) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 7305793462074738245692) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 14295408787) (lf 7600959364060951412764) (lf 14295408787) (lf 14295408787)) (node (lf 106115490054304) (lf 120955675049996) (lf 106115490054304) (lf 106115490054304)) (lf 136355549880520) (lf 3293511)) (node (node (lf 103914386186389) (lf 1135039055815114792) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053962173196812426) (lf 127553281785876) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16443662515) (lf 927848736091652124)) (node (node (lf 10994736874783047434250) (lf 1080969471202000960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 115461338054716) (lf 133605361344659) (lf 133605361344659)) (lf 16846315739) (lf 783705505100316688))))) (node (node (node (node (node (lf 548875) (lf 819734302119346192) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 9298086860234290741312) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 134153036005436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298289549712696230074)) (node (node (lf 9887580933094851559428) (lf 9297978751853001097240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1107986125593821334) (lf 93467615510536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 8707746011679214305340) (lf 139103053766813) (lf 139103053766813)) (lf 3178773)) (node (node (lf 954848893111279762) (lf 954848888547278876) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1597507) (lf 7231952416195958210572) (lf 1597507) (lf 1597507)) (lf 7181262891) (lf 3211601)) (node (node (lf 121506840682645) (lf 7822284274044454305838) (lf 121506840682645) (lf 121506840682645)) (node (lf 5167996941) (lf 101166210285606) (lf 5167996941) (lf 5167996941)) (lf 16309182643) (lf 13086851112))) (node (node (node (lf 4764803079) (lf 9298023783451228373008) (lf 4764803079) (lf 4764803079)) (node (lf 1360147563759845390) (lf 8855392028460266979400) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 117112149942421) (lf 1720402) (lf 117112149942421) (lf 117112149942421)) (lf 139104664527069)) (node (node (lf 9731956871) (lf 927825091357147160) (lf 9731956871) (lf 9731956871)) (node (lf 136901614297241) (lf 7231952413996934955016) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 115461874925636) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 13745439023113) (lf 9298275991627431346204) (lf 13745439023113) (lf 13745439023113)) (node (lf 13423386818) (lf 8707773006888699510796) (lf 13423386818) (lf 13423386818)) (lf 13429788193594314408012) (lf 3309923)) (node (node (lf 1269903) (lf 8855301946572114755638) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 129753513033766) (lf 59929625468941) (lf 59929625468941)) (lf 16712114389) (lf 927848738507571264))) (node (node (node (lf 40134926016521) (lf 9298086833846011674640) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308920467) (lf 1135026961187029068) (lf 16308920467) (lf 16308920467)) (node (lf 135254360244374) (lf 8707709977384637136946) (lf 135254360244374) (lf 135254360244374)) (lf 2023663)) (node (node (lf 87970662170760) (lf 864776894657396764) (lf 87970662170760) (lf 87970662170760)) (node (lf 1126003273486385306) (lf 8707745983091911983112) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7986798663) (lf 129755928952906) (lf 7986798663) (lf 7986798663)) (lf 3359031)) (node (node (lf 828750302635278472) (lf 1116994970222805032) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729259987013) (lf 101165002326036) (lf 57729259987013) (lf 57729259987013)) (lf 16175194287) (lf 3375481)) (node (node (lf 12953329821) (lf 8855301948771138011194) (lf 12953329821) (lf 12953329821)) (node (lf 7583948873) (lf 108863060230186) (lf 7583948873) (lf 7583948873)) (lf 16577650871) (lf 7084234350616960499728))) (node (node (node (lf 2885804043) (lf 864774695634141208) (lf 2885804043) (lf 2885804043)) (node (lf 2007229) (lf 7231754255613330292744) (lf 2007229) (lf 2007229)) (node (lf 1810525) (lf 108863999754296) (lf 1810525) (lf 1810525)) (lf 17249018049)) (node (node (lf 1220629) (lf 8855274910680699322396) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 9003074032256896827400) (lf 12953559197) (lf 12953559197)) (lf 66528037642281) (lf 3522881)) (node (node (lf 15944730714125) (lf 116553870311464) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044945627757707400) (lf 8560117993903508357140) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140753663541484) (lf 878307490117713936)) (node (node (lf 126455515504774) (lf 9298276008120105762874) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033618214931) (lf 107764488110136) (lf 50033618214931) (lf 50033618214931)) (lf 1153058410315284664) (lf 9150287701274697891856)))) (node (node (node (node (lf 1597575) (lf 7379535378184181071888) (lf 1597575) (lf 1597575)) (node (lf 1548459) (lf 9298113881832055013440) (lf 1548459) (lf 1548459)) (node (lf 51132995624981) (lf 1605700) (lf 51132995624981) (lf 51132995624981)) (lf 70926889558077)) (node (node (lf 9887797112474236461060) (lf 9297996766251510611992) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524816023607) (lf 8117333079141820743688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 8117477222917199183932) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326229)) (node (node (lf 5838675991) (lf 1116978477548535836) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 8560117989505461846028) (lf 680003) (lf 680003)) (lf 15906726059) (lf 3424599)) (node (node (lf 8117414157133615939732) (lf 927837185985052718) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59929625469003) (lf 1359910) (lf 59929625469003) (lf 59929625469003)) (lf 13724936103172250681444) (lf 138551552344104))) (node (node (node (lf 11208302727) (lf 8855337954478412857360) (lf 11208302727) (lf 11208302727)) (node (lf 130853629149350) (lf 981897974504865868) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 1802332) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212)) (node (node (lf 13892706443) (lf 1080947480969445400) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184537) (lf 7305757404690416893960) (lf 136902151184537) (lf 136902151184537)) (node (lf 133056612319426) (lf 134153572876356) (lf 133056612319426) (lf 133056612319426)) (lf 3522857)) (node (node (lf 10330428896601853558792) (lf 900819985864507432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 98531217785703672605851654) (lf 8707854071681992327180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177963) (lf 3244397)) (node (node (lf 2214830105) (lf 7822320307239519846454) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 103365502009386) (lf 131405532717255) (lf 131405532717255)) (lf 8121147479) (lf 927851487487967304))) (node (node (node (lf 110510650499207) (lf 9298113855443775946768) (lf 110510650499207) (lf 110510650499207)) (node (lf 1515699) (lf 8855392031758801862734) (lf 1515699) (lf 1515699)) (node (lf 67626206978131) (lf 129754318340146) (lf 67626206978131) (lf 67626206978131)) (lf 1056893)) (node (node (lf 5570207763) (lf 954848888546983964) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 111059801817096) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 129756465823826) (lf 15638257863) (lf 15638257863)) (lf 3440955)) (node (node (lf 6107144219) (lf 927847081589604392) (lf 6107144219) (lf 6107144219)) (node (lf 57729259986953) (lf 115458653700116) (lf 57729259986953) (lf 57729259986953)) (lf 16040911023) (lf 3539321)) (node (node (lf 319523) (lf 8855337977568157040698) (lf 319523) (lf 319523)) (node (lf 630857) (lf 8707908131370195288106) (lf 630857) (lf 630857)) (lf 13872528070710259515496) (lf 8855121781696298680336))) (node (node (node (lf 9597722763) (lf 954846689523728408) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 8117197971152999383048) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 120958627840056) (lf 6241869853) (lf 6241869853)) (lf 3187075)) (node (node (lf 10182981044251920580612) (lf 7600923335263932383260) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2072765) (lf 8560036924712169029644) (lf 2072765) (lf 2072765)) (lf 136905372803303) (lf 3227973)) (node (node (lf 51129237020685) (lf 1080977167783411752) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233316286277107722) (lf 8707709960891962720276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7852679251) (lf 878307490654584856)) (node (node (lf 57727112241161) (lf 8855337980866691924032) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092925651) (lf 1507384) (lf 133605092925651) (lf 133605092925651)) (lf 8389615707) (lf 864770297587630096)))) (node (node (node (node (lf 106662426919046) (lf 9150422809263519252496) (lf 106662426919046) (lf 106662426919046)) (node (lf 15906201741) (lf 9298276011418640646208) (lf 15906201741) (lf 15906201741)) (node (lf 64327672045637) (lf 134153572876356) (lf 64327672045637) (lf 64327672045637)) (lf 68726792364093)) (node (node (lf 85771571798154) (lf 7822284261949826400280) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737953443865) (lf 103363220307976) (lf 35737953443865) (lf 35737953443865)) (node (lf 876645) (lf 127555966140476) (lf 876645) (lf 876645)) (lf 3375389)) (node (node (lf 12282175639) (lf 8043735265026314502172) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 7453367388276404027404) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3408225)) (node (node (lf 270359) (lf 8855392014166615818286) (lf 270359) (lf 270359)) (node (lf 7315497029) (lf 101166210285606) (lf 7315497029) (lf 7315497029)) (lf 139104933028083) (lf 1135014320159031342))) (node (node (node (lf 11208417415) (lf 954842291477512208) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 963886874261880908) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098995421161226388) (lf 127558113624156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007735)) (node (node (lf 1187857) (lf 9150512885654113337368) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 8707709954294892953608) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 9003074065242245660740) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 101715094462601) (lf 1080963973643681832) (lf 101715094462601) (lf 101715094462601)) (node (lf 127008023060679) (lf 7748380189865518874644) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 3482023)) (node (node (lf 2214797329) (lf 954863182198439990) (lf 2214797329) (lf 2214797329)) (node (lf 130855776895118) (lf 120957688315946) (lf 130855776895118) (lf 130855776895118)) (lf 16712130803) (lf 131954482479180))) (node (node (node (lf 900803498022609030) (lf 6862891440528599253016) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2007219) (lf 9298140914424935563348) (lf 2007219) (lf 2007219)) (node (lf 138003542139083) (lf 8117414170323392626744) (lf 138003542139083) (lf 138003542139083)) (lf 8658034753)) (node (node (lf 12013707411) (lf 1134992876326158364) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656265465884) (lf 9002956938666584981512) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781959) (lf 134155183489116) (lf 16577781959) (lf 16577781959)) (lf 3277117)) (node (node (lf 14698127515) (lf 1135012667535654952) (lf 14698127515) (lf 14698127515)) (node (lf 7047028745) (lf 129752305074196) (lf 7047028745) (lf 7047028745)) (lf 7584211049) (lf 3416479)) (node (node (lf 30239724216359) (lf 954865381221695546) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583932433) (lf 107764085456946) (lf 7583932433) (lf 7583932433)) (lf 13872528070710125199416) (lf 6715317483540607893520))) (node (node (node (lf 11476787339) (lf 783709903146827800) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 6936642379230459625480) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 8707854095871248138296) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 10268876947) (lf 9150449837458353291292) (lf 10268876947) (lf 10268876947)) (node (lf 11806492703664571351072) (lf 107761535320076) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 136355549880550) (lf 3162439)) (node (node (lf 85837127663781805736280084) (lf 1080981565829988392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 9002893894868871446548) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577896691) (lf 107212853018652)) (node (node (lf 10920940896786378440712) (lf 954868679756578880) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133604958691475) (lf 134152767569976) (lf 133604958691475) (lf 133604958691475)) (lf 16980599019) (lf 1080943082922639376)))) (node (node (node (node (lf 4630618117) (lf 7600923328666862616592) (lf 4630618117) (lf 4630618117)) (node (lf 15906349197) (lf 1117002666804346952) (lf 15906349197) (lf 15906349197)) (node (lf 121510330785989) (lf 1654858) (lf 121510330785989) (lf 121510330785989)) (lf 139105067180253)) (node (node (lf 3154239495) (lf 900803493458673688) (lf 3154239495) (lf 3154239495)) (node (lf 12953526455) (lf 127552476479496) (lf 12953526455) (lf 12953526455)) (node (lf 876611) (lf 9003074060844199149628) (lf 876611) (lf 876611)) (lf 3522845)) (node (node (lf 12282159239) (lf 8855419025868775440412) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 8707745985290935238668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722712141) (lf 3539297)) (node (node (lf 1319067) (lf 9150422830154240180278) (lf 1319067) (lf 1319067)) (node (lf 7315496973) (lf 9002893904764476096550) (lf 7315496973) (lf 7315496973)) (lf 16980549875) (lf 927848738104918074))) (node (node (node (lf 1122313) (lf 1134986279256686608) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1135023662652096588) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949585793046) (lf 134155988795496) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2105591)) (node (node (lf 720655664502898824) (lf 9150666008041444212760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104749883086422042) (lf 7748515291257270468616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047274567) (lf 129755660517446) (lf 7047274567) (lf 7047274567)) (lf 3227955)) (node (node (lf 6789122479188201341064) (lf 900822184887795752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8486466154191170060422) (lf 93468420816916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119) (lf 3277173)) (node (node (lf 270353) (lf 7379562422871689527354) (lf 270353) (lf 270353)) (node (lf 647245) (lf 7231970447087142141994) (lf 647245) (lf 647245)) (lf 16577880279) (lf 1117009268907638868))) (node (node (node (lf 1138699) (lf 8855139800492854706200) (lf 1138699) (lf 1138699)) (node (lf 1515669) (lf 5460866824533992112136) (lf 1515669) (lf 1515669)) (node (lf 990912328639266970) (lf 107764488110136) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249050873)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 134149546344456) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 9003074085033454960744) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 14698111115) (lf 1080973869248479272) (lf 14698111115) (lf 14698111115)) (node (lf 128106595131529) (lf 6936804515414115024916) (lf 128106595131529) (lf 128106595131529)) (lf 141303419347177) (lf 3408255)) (node (node (lf 127005875364007) (lf 1135009369000869946) (lf 127005875364007) (lf 127005875364007)) (node (lf 925713) (lf 127555295051826) (lf 925713) (lf 925713)) (lf 136905641238713) (lf 702640711807500304))) (node (node (node (lf 13624500363) (lf 819738700165857304) (lf 13624500363) (lf 13624500363)) (node (lf 828762948696850582) (lf 9002677715489687502856) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389369885) (lf 7453367414664683094076) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 10537345173) (lf 8855337961075482624028) (lf 10537345173) (lf 10537345173)) (node (lf 140750441906360) (lf 127552744914956) (lf 140750441906360) (lf 140750441906360)) (lf 1925227) (lf 3162443)) (node (node (lf 121506572230805) (lf 1135043453861691432) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478159274122) (lf 129752305074196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880275) (lf 107214597963816)) (node (node (lf 10994736881380117200906) (lf 1116998268757835840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1540156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315707) (lf 8855220860888101011472))))))
set_option maxRecDepth 524288 in
private def p24496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a426a82309bfb08b405880a900a937ee01083209bf303c46fbcd8106411aae3a586aa8d931d2c3644df5806606aa6f9cbf50c262fda6f8c5470ac537be10082c09bdb07240634deb80862a5a6f4c5911bcf0c846f2c6f30e812cf60668884966b2cd459e4de383960c0a6f0c68d0e81377e0198dd703cd377626c84d10bc914b629684ae9bb700bc01d83669bb300ec26d83409baf02c4056801686430c241904dd5894e003c0f34dd38b7a372e08b82829abb197424a4d5787a6355a5cecb53180205b457e4b7b8cba11e407588631aba372a59bcb37082a10445b94b3796f61074653487d966e21f4434828d125d21f614b887c966f22444d082911295100e18b8402966b2cd459b841d17392cd620a84111669374623c8db89b9f02a45b84dcd823236ea6e5c1b3059a37260a681769b8f057c05281aa8d3f1ba434f4db9838236e2228c3e508a104fe0e4813e9b8b17ec1614dc389a213ea59ccb3917362bb60b68aec94fb150c2a084ae925b045c13f45cf836a11e432a84950b9e21ee38c87498e961d22431c1b508f212523b7c76f10f6219c147886290f70a6c14a892c8edf0a74149829910f51db63b7876d05361e0a3b7c29d05321dba53bc0950325297e53b8a7d02e205cc52f4a7d94fa05b45374ab389a213da53bca7714ca05bc5594885861200840778d810641100e2c3840290e722144394dc1862e0c4421b4dbf82a6024c0c64dbd8cc214cc3154dbb8b860cdc2234ba18b86111a59ecb3d1742104c5cf47ab982e2d642098c2c8807038c20147758f1a1eac14b87749b73197424a8d4b05f136de18a8519095d36d6253800f03d136ce0cf81a5027d36c60178054913710141ff811d088d1ae636d86b8910b221414b828d127122164aa8291135121ce44288730516226a6d7c0d9080936b600780549b5736946d34da9801a01526d3c02f03d1369626c84d50c9108e60e982389b47070c09f4da1862e03642014d9f8bf60b124eec9ff121e0b344ee4d418cc235026cec6630601366e18b840290fb21f414588909b3314c425746798e2619e26cbc4d103c936560e582e50601026e04d82269b2717ec1634cbd838a02540624b2f838e0bf22a7c22f0a97153c2a584ae863b0c2418e4b2783a2018c0ff4b25964a32ac1a78ca0964b0d541a48cbc96372c945938b1b07162cba593cb25164e0e2458f4d9186aa12d41904b27871e2c965938b2507422c5a6c7ca9501722bca525c6430c7a17aa522ca4508da292a33bc30d0a0e19dc6c44cb187220e346584d8d803e361a6c5c19f034a05026c4c1d100d607fa6c3c4b906451bce38986f29b0b067c0d281468d1b1c4c3464d83853a16426c0c6f50d1f1b6c3474cf589b633d26bfccd507160ca46544d7d8cc618ba112c53d013608926bdc0a9018935e61758d778cc60c0a6bac1cd060518ce04a80930c6600cc00b4d7386120e5c25c831e9a5f12dc6974d7181921a1a6b7cd5b0cbe19226b6c5db0bc2192235ec06b03f903263a886bc818703240d180c2829302ac0604145828a06840a44d6b820610e26b4c0e3080d359e00d831e9acb0c4c01a80b50681358e00b8cfb04920a0a6b0c07506f1357e0ab815306f1355e1ef83c91069352632c8d491aae1b7435dc75d0d75357638b86998eae1a626adc5f70bea12ba6acc07506f5355e29e81d7044d1cae05a872a9aab01d41be4d538bfa0fcc2304d51890e353e17986309a9b02a40614d4b8dca1c6e38e871a9a930a2c6a24d47839a031a6a2c1c105f5066e0eb853d044e066c1384d438c0635062a086489a7f13cc2f141958b4618b20c9c193033e065269ec41d019a03c269dc2970522268a69cc1c9028d34de2a385668bdb140c63445e98bda18fc2f44d358cc218a2699c70d0eba1a42698c611074e14a2697c6130a5134b628185249a571414292468b8386050a339c6f10ce61a2c0784d29863e349e2948d258dde1cbe3a2872e9a47184c2c94d218ce61cfc2c94d1f8b8e048c14146ff8dfe1d443754d1d827204d40d54d1b8976008420e83229a33157c2ae86489a2f105406780f09a2b171c09184448d4306d40ce84950d421d7438a4d138e6a1a2a688c6ff0ea219f2687c5d90bba1922686c16f074e023a685c10f0b5e04c4684c5d51a0f1a5438e874c9a0b15142b34b718a8e08ca5b4c31516d115ae13b852b806e07a2293c52b092e149a2b2c5650c8215aa5b4c51900fe0dea5afcb6916e209845af4b6984ce096c5b44d038c060b0a069c0d501a606aa672c6bd0ea21cea395c551076d18ce0bd8183012606ac069872a8c6318c431e86328e57025c00b817b0306339237ec7130df91bde3a886fe8cdf19bc37b470586221c12358c7510d611ade35b87008e1719cc38546f9897e0cba338c6710e551b0633986c08d6f19c437c467786da19dc35b4d0195ea086c5804705885e0ca233bc6770e0933fe35f86b38e8a1aca67ec11d0242005a67dc11f0236005a67cc1150226005a67bc15708c133d601d81e899e7071c1814cf1840608c2677c1a1034a0642676c15302ae0df2635cced18d60e9462e4ced87260e34631417f82fe061c0d54ceb8346069c0c84ce9980a15646014ce799ce0f4c1ec83df1051339e673883b07b62872673c3cf07aa20ba672c0370355338e6718b2d07463352671c3a507422ca2670c1c105ed) (q (ReplayFast.packedGroup 6 0x1b0c064868d0e76360c0774ee185220a4c0778de10b212c9e15a8505164d0c3e2ba80d1061d3b7e1af83269dbb15c42c84edb8af636ba76cc02f03c516062c285808c3317c430c4cf1802e375c678459d8b3a152a76bc66d0d0e03ba76ac11902813b4e31f86470ac53b462d7810f087d3b3e0e582fc9d9b058430284609d97029405380169d93054c0a88ec7809a005a15dc14d0be20aea75bc5c5050d0b9e173830293c707340548eb713c608c2762c10f0b5e10f2761c52110d53b060e68eb29d7f0aac33383048d3f0b4434f4ebd85c2398a369c6d309293aee67d8017047e0a0a4f1c64113c53ae612182c49d6f08447034eb599fa111a15fc235057d3ace17082fc96371084232475196361d446718ca49d6300bc02d4eaf82461122756c1bb02613aae2d785d09d5305440c64ea788ee244206ec0e101ba06aa752c3f5092139566638e5516593a8e23d847d08d62482750cea108f611fc42e4ea1916611f44304e9f820a0632129cdcb022e094c0a14e9d88f611f423a891a93c70b8418145ef8be217bc4f14d7785ca35da422c3d5077e2112733c0b30a8a399a74dc155058d3a662ff8603095d3a5e0228e5c94a70f4c1e48a3290a73a5c42983cb14a53a5e1ef83c910893a562a880b5077120ae1df83d5079e20aa749ca49077e294a748ce9110a60f4c41e4e9187aa0f7c5244225837a089432d86bb0dba0bea747c0b103ba08ca07cc0f9002d3a361f684449d071544741469d83520a1a0bbc69d02ed3a2e23f847b121d3a2602e8a949d0f048c2234e859bae08ca741c0b504653a060ad81aa8d3b1a743684e7f83aa026a34fc14d0be21a7c0bc46758d2619d23acc1190edd0b6616c87589c1702d47054e7d81121bb634286f48ce319c43764e7b99d60644060804f1cc139e63018209058d39de64d8b6d083a320273acd3d00a939ce6a084949ce3069c0634e6f8d261b8417d4e6d8a66159a735c3350769396e0da80eb1cb6218a734c0a50189399e19a83b89ccb03ac0ba42f985f205e434e86e49c8f19842998d368eb31d641008303033e068c7234e638cd235d215ec14d057939860a88153002d397e08c8446857b0b4415e4e5d821a04c26bbc1cd1aed04060e181011b16063272dce010265396631f86430c5d395e342873295fb2bf457b838915f139561c68c149ca716fc32445818b021922728c1c71c9f19a41814e4d8c8208ca725c01f0119392672483a30722302a724cc11071a30823acc2010c7a190416381a70eb1391e3ac8645058d0af62f882bc8e6b19a42b446df8c321cd436f4e4581ea005a721c2f71c2604c2720ccfb050938fe04880169c7b072405f4e3b81521d6610082308d3f186434f87589c7302ac0634e37815232f271ac1a303520502719c117050938c601781e69c5f0d740634e2d89a2079a715c10f026138a62a280ab0ad236341dc4e2782ae118a712c4db067d388e0d380c09c430cc41da4e1f86620ee432384469c3b02a41184e1b8152383270cc1170285385e1cb8af68e731b6c39c4e15805219b43754e138d2a1b92708cd3d00b1383e05482011c1b151c1184e0b8aa208c2113c53f044d37a634786a49b2313446d34d8d899e13ea3d5cb370f55361e0d481469acf125430c8d418e6a1c5a35cc6b90d4934fe0e383049a7b00ac01681aa9a63133c27b4d2983960c12393c19d0e4d34362a283b89963002c02a489b897637a2439c5450ac11dd62e3876f8662111a3b6c64f0ec711fc24a47618a8e08ba369c6d30e3d1d7e04180c28ebb0c5c44d475b861234a23abc65509291d5600e8d0c8ea712dc6984751872632c23a5c3a51b191d1600d8d908bef17dc6a0467780d619da39fc76d0ee91cde3b788728e3b0c246c347138612359a35ec5070d791be633485668dd30c2c37c46e7804234f21f4c5b91a7d065632f819483ff07440ff41fd83a207f20edc1cf03b50db6186836c8477074c11d423783a608da18fc309063d0c6e184831a86470c24191430f861e0fa2197c30b065d1b6e37486e68da71ba436946af8dd21aba0cec71d03391a7638e869c8d2b1c7434a46d98db61b62342c6db0d091b1636d86c480131c4c00446838e261a0a036c73700d91ab639b86ac8e1f1d2c38747358eae1d52366c7570d991c8e3ae87228e231d74388470d8eba1c32365c75d0d951b1e3ae86c68e531cd439f46d78e6a1b5a381c7450e0519fe3a2867e8e0f1d4c38346a78ea21a9a336c7510cd91c263a887088c771d7c31d47278ec618ea392c7610c751c8e3ad863a89431c9425047218e461282353c72109411a9639484a08d471c9c250419d8d4e067233dc6a5033919d6351819c80db19ec03640098cea0022336c66d001138262168e0486df0c341b743eb861e0faa6aec1c11ab936be18b8dae9b2b0aa46ca4d458cba35126c4c5071b11381e0e68d7a9abf0c546af4d61862a35826b4c5871ad1355618a8d549a370c2468d4d59862a3562194c31506510c9e18883269c0b0c44194432586220c921bfc31506fd0de618a837886ef0c541bb43ff862e0ffa203c317080d100618b8400867f0c4c19f434186260d0219ec31306790ce6189833886770c4c19d437b862a0dea1bec31506f9101618b840499db0c546764dd9862637626e9c2a71ba535e60e38d789c0704b4700c7190d271d2c3494dff83c6) (ReplayFast.packedGroup 6 0x1622806d00d1d5e0c4c2a5500d862e152a805cf3506c1402626584f88c6b0a8431a4d07821a16c468350078906354a36ac6d505a940161418281023e079a801c1a9018d40060d480c49fff067c1814ffd81fe05127fdc5a50bcd12ae25585529ff308f41624ff784a218aa7fac4cb09ed3e162a68f849fe709141624ff187e633da7f7cc7318be0e945854fed84c218aa7f5c3f308b93fa608181449fcf0fbc7f2c4450882048419e4fe3862e0c4c2204fe182460a1c68a8fdf862e161c2574fdd8542372a7edc2410505380e15685e68c6b09046e545d7837603ac70188628ba7175c31a85d29fb316bc2ea4fd7895e0fbc68a4b3583ae2cd2348c4470d2211024f5c3bf079e27aa739ce730c31389e2438e269a0f341c2e8498f87960f544c74fd5847a347a7e9c123050d3f461718e509f2b0f547ca4fcf855234a221ec11108793f3601883b487cb0f9421e4d33838a323a098cd3302613f2e23f82d31a951a4608e8404832f065c3484fc98b620a542ea4c6b81be06aa588cc6b16222c1c1c58b089f8f185c3098c78959f2b3c568838d14e52b3e1c58ace8e9b05840ac84048d2b048c14241978d8e09c2099c5d70e9a1a54097c133032e04ba6b2cdd91aca08b27e2c293134d3f0e4a9828f126d3f063fb83c90fe93eee7dd896e9f7f0a7444c4fbd90e2254c1468936940b27f41df8a049f770efc4b44e978076079a684c5b11a123a5a421c843077e20ea2c6c5b10b193d7e7af86e09f73190432385ea9f6f002c02d4fb58b6204343934fb3805e00b41434fb187161d6a721c1b91c853ebe0d480be9a9735746a58ce0860b07341824fad8c82191c2f14fab991e02a42a9408f8b621752045c7190b623d7a000c08f0002022a7d4c35d00623d327d3c0a904593e960e2818c9f47008420e857111353e862b880cd047513b6276831e9f3f03c4002808c9f3b071405f4f9b819a3dea7c5c15101c9345e20a8d169e230c347884d63895a358a3adc4b90eb53c5e2598f169eeb00847ba458d8c9a1632691c4b71a453c761c58f1c84a70a841294e97836e3a5a7b2c4cb1f153d7600f8f649e57007c7ae4edb89723caa15dc2d105751d2e184874a8e8b0c243a246bd83a21af20cdc2930b62066a670c65d19c110a62148eda9f3302ac6864d958cc636527cbc19f034e03127cac3cb12c907f6031850503f93e4e229837c9cf7071473d4e878b8e3a1a7c8c4cb099a1922173c1c705cd3e362428f8c9f1f01cc03782309f1b0fb467b4acb95960d4c1a68ca095972b2c1a28ac09f1714242574f8989a60cf2592c035035520d61e783db078a20d2566c3db07b20f3c41d4ac5953602e457d4abb964a2aec566834b15892aee5928acd15753e1e15181e4959b0d441a28acc991f02ac0d54c83837204b263fc31309b6356a1c7c38f07420e2c647438f99060e3c63f4f858a9212ba22cc07d08b20df27c1c65f0bc5371e0e48dc71d023b1a7c0c5a70bd13dfe1c283ab14613df620f8e049ef715c411c4f7988da22ca152c2a502851d1e2bd84068e1b1c343a34f77949e0f2c4254f7588263d927a4c40b07123d2252ec46b14b93dce37a8f718d0a3c027b7c56f0822164a7b6c3ab1ed11bb6376808c9ed7070432e82fb1a96357233ac6ed063d0f9e1f3832d0cd904ae33a812a8ce719cc18e47258e921c927b4c02909920cba68bc56f1bc2345a7b3c1bb10f7195424a887b0ba9342e14e8d0a9a4334843784f65871a0c8a7b1c4a9080d3cee79d86f49ec301fc28c837e916b0efc1e488ae8143229c1e988b4813b0274050866c9ebf1d242ea4f5d87460c8a7adc0ef1bc337842c94f5981b210026b4c3171ad13d5e2868376887f00c419d434f8b5e043c32b829b05f61b84349870f0e9204c421f834f0ba93d5648d846d122d3d4e3028161058d3d4616982d111113c762818e4989723c7257ece4915f9389601d8e248b1b11dc2c6875710f617427a7c6650bd535c6066857101de19c66b8823a89db19c42764e23833e388a7a6c4cf06793d2e0788d130d013d262268a389e8f14341bd4f458946079a7a1c51906f93d06032839301113cfe245815709253cf603285031e79348e691816d0e821a3468b4ef787d63bdc3744f3d87260db279dc68f01dd3ce61d2831e9e6f01f403f82c69d5f171c7574f3586720d04018836a9e67081c0ae82c09e63114c6d74f2f85a2164a17cc1b305f13cb6068857507d53cae1c585030a513ca6002823a9e4f1b6c3a74f258e521cc2352c23b0d8a1a9236ac0c90da93c8e32b82fa9e4312a42d5499d91ba268c166899c8cf7033401080ef1ae208e2036c06d0cf53c7e00880969e3b0c8c69285249e370b444cd4d23882a15bc6914f198822164278bc5cd0b213c56035850707560db2771c2b51dc51ade35b836c9a93028c6a446a38dfa1a8a789c25f02811bee69086fa9e23141c35c8d889e1f128c29a4f0d8b563c2e25485349e13043c7558d079a0e04b2783c28b13753c162868d589e07114c1ff4b3d883a2cf2780c06301113bfe28c807f04193bf6283836c9df722c477cc9b9051a0a544ff4ef78e161bea77ac4f50bc53bce2868d549de310247024eef8016025a776c4531aa93bae018833e9dd315ec2d5442b88563812773c0e30b0e092a772c50d0a693b8e000800303fe3b8667f823a9b0715c40668ee10472))) (q (ReplayFast.packedGroup 6 0x4fc7c482b0877b0f1c1de82cd139d3e261278fb300b5379e0188f88846f04dc0d540879aee093c09f825f04c2087402983430c12191c0438551211a400414382b10b963e0c1af8c3516a2379c6074087827e084c13080530a1219143208647010e36ac1588fa71f06132c2a940878426096c12f824f04c2087405b826d15f62ffc61a8bdb16a22ed400e8571056a08dc0b68063010e19fc35f4f359c0a14241b084d31e6a40342a950379b5e121c81b508d805e29ea22dc1a508c10f0603e845b02c50ef61de83c0a10705748284de78976008420e8de70b293eee7dd83d32105422e8458b59082e2d2a845c41b0832305a844cf6b078d226e2b8889aa10f0bbc6de48ff851e24d247ec24f050d0f0647e88ff078223ea4d3c2690289135626a81e48ab7156c8324899934e0a4444c46b98a0e1ae435e49618a2608824a5c6470e6e1cfc7ed828509aa3662497c94b12c20a3c49748699296258414d8868a10b08f46e250779ed6254a538d07712a5298653881ed14c124c6435894d051a24c25d4c96b129a0a3c4984a8597522b940f68a84975307c40f58ba89fef191432082571fed3fb6322864104b63fb2841c3c912c90bc61cf83851645098e17886450c82098a840c1c90e7328440a0455b8e72156a83fcbf317ce0d5454a506389d613a452c434f83720d3a78ed06314393bf60358efc827f04fc061489b882e226a172c1cd05ca367256bca3b079228b23bcc16d1a2d04fe32286410ef215542a085451aee0bbc2998dbd0c5e356480185a5085609841348fe3027e0c5c39f8bed152a2f9c5fa8beb1e3a2d1a53fc86b12d60a6c4a6478d8e6e2fba3bcd0450b4a3fd42d48e0506d61de23c1ce0506d51dfe3c6877f051e1e0a53dc4d503cd29e656b8a7914f6104453f4ad7a0fe10742098ad6a0ff2b2420a8abea0fb303c61a841d16a13d262119036969f2d345a98b4b1e922d3a838c7291f6315bc2c947798ef23ec4265864505de36f4819c5a509f5288e51383c914453ec68048779843a35dc7d882ef012a40cc1938abb05de19146de85a9042209841348fe320e205143bc507b89ce174a7d8c21d1f6241ec04890211efd41ee10e855109560f427d8c32720f6087430486450c820c4c269907d1f12002c81082ef1f5e18ac2a982691f6141f6189821d07a30bbc1e8507b864e0d5a83cca9b186207bc5c75077928a0b344694357a0ee0d441ab8a98a0ef2a7c1a98c12a0670c4c642c6450c8218ac2cf8a7c939f273c1e989cc972f15246aa9032944b2e5c63881ef15511e861df8a248f3716947c147798f361dc43d887a116f61de2524c4eb09d2292259ac9ad14362cd44c54ab5990a2ad41a88aac990b0d5c1a98c84a0eb2a6c1a98c0ea0bb19043238ffaa09b161c8264f7f986630646188c1f0ab23dfa60ec385072e302a604cc0918260d1460e4fb189fe30cc54d8c1f16a2303c00c8fb087a31914320862b0b3e3e121e3d05d07a60f644f443bd877a0f441e38904877b24341de8912a0e711bc51c50718c8a190416f8f530c5618bc837c5a90919341e14a8d06a0db0f4c45445d38cae174c17d506b81ba1002834c64709a63f9450a5067837206cc42d500f8c8a191c80750658cb60bea831c3c914314186147829b10fd30261a583511811417e5f78c310b9a30d282ec9fd079e27ba732c1af1cc9098e31682630325156e32d855aa0b7190432385a50bc9416664d85cd192d415e189831106c541560718436a05f03642c44faf85de1914320862b0b3e152a749ce8d0921294e0ad902e93cf294c74948e993ce0b3c16988e893cf249c16689e69e4f0fcc24948278fb6209a406c1a50352020467c476b8a2608347d7807703551b4e23f864f0da51da63b583bf0ed1174e79385d283b700a40ed4763820a064a326c64d0ec51f6e82a87db05a2203282ac2cf05a61f62829c5090a69414616e82c691e711b4479504f9f2a025a822c6450c82087410c862a904741144114fe38c8a3f8c53e504d81c61012825c82b106a20a2824c6450c8e0b7480dc23d20360b12823c3df07aa27f2822c3d31039410e282875aa0830bb407d818c8f5f1eb43d783cf0f6540fe7e58904a07b319c638834718bd40ee62f834518cd39ce23f8e7298d70b7411e8f3281b7036c6354faf80f63eba255c31309553a2e745891120730b3c4714e8b9f960b344ef4a5d9d1629347458a5ca06f036408350358c8a190424185a90c59291658a8c8d071a3202470c2cf11c1247e48f8a44a05f40bc23244ab862a12ac819c0ab076940c615a8676a05f118c1fa8492a05b029c01e502b8c8a08541628fae9e3b006c2098f1c923f11f4235891ea05307040da81bb10b13ebe289820c817f071404a80be942b134c19c4a1183423eba4e3ca1511ea0b444e348f991f211bc5084fe385de167c6de4eb59fc63ad2801c1a12005409e10e80c2a04b0884162820c940b28141e483d313e91eb61e283bf0f59408e3228647095a16241fb80168957129c25550218a220dea7cac07100de06aa3facf950fea0efc3f9501f878a1fd280ec03506791a8623e8966822304443504d399bda06a469c4e71833e39c280dc1a5050527ae4f589f5078a27a280cc7a5202f0efc3d3501586aa29b2809c011020d404614d847d1a9540060d090008d4311bc0a786a09fe312147f8500f8b3e) (q (ReplayFast.packedGroup 6 0x43de2de8282a1eb08fc13f50f3899e0d6427d50f19cc20632877ca7d0ac53b5e0e7802502523b5a876c01d02da0232875c2d11381333e5bf8cad0826333a874c2a11c65439e6cc862a9c07169470150e58516438e0eb8b86a1c31414294416f82de2ba40b88af4a1bf241c23f8a3ea1bb0c6c6f28f169cfb0744031866c8e2739f43894cc188223d746f28fb0997733042088cbaa1b7033c20a83eb8ade0faa2ccc599095d436653e8568997b403465e4339899e0ce286bc1c30281435612b82c4a1a7199433085aaa1a3073417e50cf8c0212bc1b884628603058430282c4855f0abc0e583009dd7133c77550cd8b761dba865ce0506c1432615681449c07197c701415f82be056c00b45bf87f216fc7f24d09888611040d4864707711b7e14a8d0885ef1b7c17b46018bfa180425750c78a8a0eda862c0ab0771430e03e837ca18313342df84ae8e0f01d404b47018e0e1c0285fc03106b6016a85ec00d020d3cc62118f30a17701d400b50b980de01d41db40d981b2005a11cc5750471412e33182fe86df140c1b74a198c2612dc29146b983a21ae2415d04b10560f2c50c46af83ae023c0fa86af0e9d42de2de8648a03b14bc2574d0b836e010c6854f4380fe3d0a49fc03b127d3d3627784ae927f136c19e48a59066010c45248c9894613ea42dc8c90086216a445c93f0086222a0bbc14d02ee0af277bcb69015a0dea2bfc5830afe1922762c5bf0c92160c2244e139e8e2da4056c0ad046117467a684cf203a00ec5b8457389a207a22abc5790aee192229fc6651a6d089e16280e50c0a17fc1ff40a38146089a04dc53f03ae026a227c65d03820bec37087490b5e17542e8810f1c26139414d85af0cba07041e485571ed60bec37086dd0d261c3c3918c831da23b142b9844f019e009c77b4e138536384a85ac5330ac942ce2dc85b7095d42c633382ab1a7d14b6332852d0b6e165c2f250af855a13f2153c2a71c6542b62dd83310ede06a41dc50ab89ea3d3a688cf411a223cf2709cead1c2635122e8c10f0b5e195c17d86e10d261c3c3a48c831d8a10542e850a98cce0c12853ce1320c942962798d5aa1470cc474a50a18536351284fc0ab1c5e3e6284ec5bb088d426e1fe8464a13312ec37385711bc1425e6188355181d40ce819895ca12b135c324509397e22fd43088bf6a123389411985511429423e00b8dd7005e08ca3a3c4390e8e10ca73fc6bb1cfd422e0de85d2a11315ec1ff5083894a407282ed08b182230ec20e8b52981b1064606505b80b200ac01883b8806b0cfc01a83b6a07b00c402c503392e613944b84c2b9856304c2098b549ebf3d7c17d4c29982230a42098b52a01b068c0d3809520823b2a7fbc4890c613eae322863d0ac53ae62788d5a9cab18f432185e29bcf0bbc3184dc78c8a18f42b340f389de356a076c6650ad1000e079800301d936ae267835d09f12ea6251850b1ada13da4d0c2cf11891cfe79f8fa5092505be0b78173169118be1898e54895701fc77f8eb9002d0f4647789c305a2281a172c8c712ae0b4449e413f859e2492043c08713420bbc1108ff7175207243228513018a3e5c05480a52049021e320864505de268431585a90c5e1cfc7d58ba9027e02ec2b280950122123404384ab04a733e46e340878e7e021c4d08ba90392094c17282ef1f56416c30486410c8a18ac2d483250aca0f446d5892f1d2a3e226d5c269207a36aa1e8c73f134204fc18983d11bcd3e9e7b98bee9d93072407f8ec903192686298853317520724043821d200226842538fa69a4700746914ff1840e420a7a4c18b1e913f6e2e08fda8c6b170431a4fed8bfa3fc2713c5f91c4d1a562e386949d2f136c74b43e786160f9a352c1d30d492ea6043873f05de3eac82d82e5027e191c5d48ff700b63ebe7d9878c97531cfc19382ef1f56021c82d82e5043a2ea27d5c6450c82132c4a590330c553e9e0e49001018a050c07b8eca9ee7302449742538c8a19043238dcb022e094c0a182590c552ea65f78c0f15f60e6453f49b397523dcc4d989fe9ee70a2c14c89b893670a4c4d149a19f2e3eac062492f925e26cc1498299134126ce4d9828b13e1252e2ae9008917716a47024779852e0a6445d473f8ef204fc043905d00a60b94323894b0e6e1cfc7d78ff7211a0a0272ac4d3095d2c5e72a8397073e0e1458b4a7f94fe3dcc7d389fe9ee70a6414e88929e6b349418d4dab97ea2fcc5f38b470ab20e5c01085271a4a35ca3bcc13f0ef2021c82e805305ca191c6d5825705021e326d5c641027e1de42d4859f0a66021c82e8ff5009e19146d58a7b0aa214cc79a494b810e2fba3bcc6410426087432282ef0c5a14cc09f808720ba3fd402982e50c1202dc800894b1ee63814704841f17ee2fcc5f28af3168e2fb4259801d0ef13dce2998ff506862fdc5f98bad17ce2bcc259801f07323dcc18f4fa7852e22c2605c00d00b5021e04385331fd9273e1ca83831815021e0438fec92bf303c1a28c1883ef07dc35586e0877b0ef4465494193fa276c166890c877b2504166894c84c7257c1e98958810f021c4e781c9027e04dc647821d1f2d021e0438d7705120ef404a826308ce42221dec13f010e379c193900918120ef26b8c2b51ae13e261ec83cf078a28c21dec08705de35dc12782131b8a0ef45ff49cf9aee191c04390090f36) (ReplayFast.packedGroup 6 0x12b612b826104d20864108821d0622129c18b84ad21f6445c16c87651c8e19842d48dd50ace19ec32390ff200a1dfc25f828b0f211d9613084ad21f6445c16c876704ae0c4c18a87650f1e1e2487e82cf05a61e043bb815582aa0b023b2c261095a43ec88b82d90ece095c25387870c7e18f4161878b1baa401425f87648f171d847068db503520a0a3b2c313062a1d923c3d11705b21d9c18983151a6e159c6ea86470c8a0a0416184bf0ecb1e543cb8793059e43f225fd0e5097e1e6233dc7bf0f1612fe25f8bee895b095c13082690b4a169c25682d90cf61ae618b8b511aea104c613467b86220c5c3c58c0f17de309c5a88bdb05160a5c33d44bf85120a648a582d8861f2bec6ba84df060e0c441898315062e087410884bf0d72098412f824f0f3e37043b28c091832309c60f8c33176a2d445ed8503071601ac010830e8d732fbc5c78c3303da1ef43c344bf842212d41838313062a0c5c6ea82231832309c60f8bb5097e1ae42b78575186a095c5ed4ca19b821ed21a3c31106260c5c6508347199a104466d4d758622303a59bd15318bd0f9e3338d74861f034418e86eb0dee1c24336836d065a0c3a0bbc56f0b261c2437b80c903a60344796823b061e0f9c7978efd02ed1ec60438e1c8cf715d433d47858cce0bfa3b8c23d050209fc321911c8027415c54d831106262b2c18883170026098412f8c35166e10dc3d840138f0a003c2538bef03e207ac6188b8f09f213ec6ea81e90cca004c2de85e7052e095c6e587708f7b0c4418a8c1c8f770b8c04b47a98c8618f42f347a78cbe3fea3bfc28922961dfa3d2c08515f5076e26481da8f3f0c4418b87aa8efb190c315477389121da62d486308ecf0c4c18a91a285b30c4c3b3901905b23e643d447678f4a0f543b342d987a61e92009c2d913c6004a00ac08722e1004e00a800f002644248d4901685b31e9c16c876923521eec7e883cb0ef90ba613c81e885b31e9c3b482e90ee646a43de82e1024a46a416c82d1079636b46f5878885b30b648d483cb0f3d1ef61e587bc8ee71da48d4915507961dca8d5c647045d0ba63d3866305d2444c18181a30f762dc414f8db48f771da48d487ba8ed346a43b44d9d838e0bac6ce44ad895a44442d547bb87960f7c3dd4fff8c7a0c0a685c65309ce342a6cfc6691a6d0b6e33182db1ffe367a3d3c76723521e9c1e187a4a35315441898315016a0eea8d3c1a50342063a665cccb1952104466b51a58232110a8d1c545076546860e180ff031d467e11e90f6a33b12ec660519b894a13bc877519982a203ec0c751978b060ffa21dc10f0d261c3c641840f0875465667a8e82a3270a7414c889c924f249c14e886084c72b3413151918c4a187c3244e939d26124a8c7c39910513f3e3348fcea31b36342b4518b91963f2c4b64619859e186248bc46b08fa11d448b518981560312303c4550c0d461e018805aa30b19948c1c5690c8e178c1308fb8a223199c1709110a30314242858648a2ff0e541ce8b189d5b043414a8eaca2fb3f2c3ea517b806201528bcc24f1fa53f8619b85c71fc145de2a584af0a1e08c28bac2ed032545ce2bd90d294b724645058fcb14b545c61098e1c938f197c2f548e78a12143c70e413f938e04fc47382d313c904fe166813ea2d73a0c810916aa2df0f2c4b7516d83461904118516b96d208ba8b4c72f0a4d12ae77f82dd0955459e2bd84048b2f165c257516581ee050a8b1c1a3028545867418b68a2bf096c11051078732007c18f4b1da20e2cc48838397163945561549154a2bb199486c515b892612448acc453086d3a967528492a2af294c2484b3d89762cf2898c4a922613f5e18983371fad45561708ece85c70b8c5975153872e31ca8a8c01f096a1304276514f8cc215a2591c381164545360499012a2970b8488b51498fde0a3c3f55147a28e2e041328c9aa28f09a41338b6ca28b088c74b4b2387322c8a64bccdb04ce325a44bc265192d1f363e68896a28718fc32385689e530ad479481fea2833a5c67a8e0b1a3e3762098c10f02623b4289fccd919b6184c64b50438c26410a89ec0a9046544ee05590c6a27316ec2225137822e14aa6fbcdf700053f4e2e38fd2a26b0cc486251338412180c1645131840a153a897c26504413d161be912d1e89115e28a845706f944b67a18e0b06f144ae0f48d97006608c2153c5bd054d0abe33382ae9cbb0a3472e51298856063a7bdc06502e60e440464f2b882e3caa0ecc0c9039e15c406686a70cda07647bd5127894a13ea892c5810495448e21c8f93086d44860ad83f508bd447e5d68bd3056a2f9245ac503070a14a2050c8b5014144760d282c4a23717041208286a2330b8417f51158cce444615582fe8223195408847cda22244543e651178cd20bfa88ac3d511513fce2ff8ff2a2270ba48255111a0da3af445c510f839a3afa182c6690609443614c8d44a21716942f44b35966a2562884c7a5002d39be09781b91cdd08e60688238a20f0e641cf8cb2a20b191c846828498bb14341be4b0998ba2c1c1c08b0898bb0e641c38c5c99bf12e425a84bb19bd440e65d8534a20312d425d8cdaa1ff317c636841316c53efe14c8fbe942722fc14b8a12965b3d0c11042f185e22cb41c38cc69977128c27b4ca19976328287ecc8b0756323287dc4a709ed43e67438e970d29)))) (q (q (ReplayFast.packedGroup 6 0x36cc0c64d7f8166005a6bac2a11c3135be10484ae9acb3a5c395893e8d471a8c1974d6389a2133c01e80169ab71bfc30081629a8317e43154d2d8c8e19042f2442388463682688c2f30325134e269909499ff0fdc2be80e4801f003c8ae4253801e094a255c00f095533f600791768b2f003c2cb4cfb801e466a67cc00f1d0933c6007913081b3003c06c4599801e166266dc00f2175336600790e6999b003c8674601801e1802664c00f2181331e00790ee82bf003c0af4cc5801e43c2660c00f21b132fe007908e997b003c7304cb9801e4032655c00f214903ce00780f28a5b003c2964ca1801e42ca64ec00f1c81325e0078eb89927003c7a64c91801e4072642c00f1d91320e0078c84901b003c4064c51801e3f8a626c00f1f092f360078e7a9797003c7b2459d801e16725d3c00f1d8d2e760078cf0972f003c7654b7d801e3aea59cc00f1c8903e600780f88a97003c2a54a7d801e3a624e7c00f1c7d25d60078dde916b003c53e454f801e153a44bc00f1b3120d60078d7e8c67003c319482b801e35ba3dfc00f1ab51ef60078cfa8eab003c67c4753801e33f200bc00f002d12be00784ae8d0b3e5c04044558b06115420346818eaa184434086850e521ccc2c9849d0ea51d6e010875a8dfb199437e46a5819a15c435247b989ea16ec7a747b78c8a15a23dac651071d1e5e0da8796895b12e425645bf894a16fa3d9c835105501ce039902a8f2316dc3c847af8546467a3d6c4bb1e551e7e0de90648f3b046c87a415b82b6426a16fc2df21091e660078dd68f2f193c7394795884640da3c9cb9721891e462528fe68f1f0744788478b8b82358a3c4c15120811e1e7058d648f0302ac1db477f8dc60bea3bdc119213904be021812e8dfb13d443946d38582067c7ff82c28d53102470290fe8cf3003c0e4864d009a3b1c71f8e688c9b003c0618ded014e38fa1e1c1b50c990aee0d786d30575023e32a808e8693003c65e41db8aa24082025c3490976006c012826f03b61aa437e86790de63da402583c3063d1dde01084bb1b05168e00785a30c8642947c1470d9fb21c34768476783161c1a3b2c5b909b91cc64e78c210702304237fc00f0bfe180c7a646fb80361d6a374c16f17391b7e46789511f9625d2362c12915351af60dc90a719051ae625d83208d1f199477a467b8cce446230cc6450c5916462de82848aeb190c31644bf853241ea1c7c6191a8235721c4c38f1922321c1c48c9c894f194c27286de892f06e4832438d9c021d5a1a3c4b30df61ba218ec10f19050c5e23f8db8862b0a647e543138cd234fa188c2d11b910c3e2598d16860f2f9c5f5838b17e90b662ba84968363070c0c68177834a050a046c4bb0ae208e436287431e31004e2de8280801f35d40078315183d003e187838d063a003c12f81b0801f05dc25f80130426086c18e800f061e0e3400f84a7011a3d7418f879f0686095416c84f8811b05dc25f8213063a003c1878065071a007c18b86eb0dea1ac43428c27186a2ed46c4808d05a233020bbc4bf0426086c18e800f061e0c1c18983171936324c6458bc10ade10440e885071eba1bac35886a70d7a13241118dd51735004e18e800f061e0e3418b83470de21ca40bb80130362039c1328897228e324c62a856f08223c5a0d8c79f1941004e0bb830f071a019400f800f063a0d1c37a8685011202dc009825f04b636b42c882a11b6905de187838d00ca007c007831d068e1bd43428089011a06c437887290dd643b47bd831106260c5c6048c191862309c61a8b51082215bc0bb825504be43745e94347871a007c7ae8347063d1646032801f060e0c4c18b8c9319162db45cd8f75019e073c70a431d84ce162c007830f00ca007c041830706260c5c12b8269063a451c6498c8b188a033c2098f7503a61bac37a80c90cda1a3c11c802901e209b46da8b38863b09a4007830f00ca0e3418e86850dea1ae47ae431d8b220c3a16cd1170a660b643dc82d3059e1dec0aa879c801f12ec24c84bf062e084c10d831d19a22f3464d849718a209543cf800e892f034411dc2b5047633fc6c4431d84d21ae4007c30f003e0e34032800f097e086c24b8313062a0c7437586f50dee1a141b690fd0b2343b45a8400f892e004c1878065071a007c007834300b202dc044867d0dee1eb41b644bf897e12e461944bf861e0e3418984bf197e0d141d591070f661bac8d4866f1ed237545d344bf861e01941c6801f097e164488386f50dde1a143978089079a34b22c8c3a906861eba25fc38d003e3cf468887b30dee1d9c37587b707ba441a256c3450756441c37f8f3c861f0c5c6138afb095a086410e831106260c541878ca5197232346638cc909721044309856f068a0e5c690831a861f12b461a800f00262bec2568219043a0c4418b84bf0b220c3c3a0873d0de61cbc33d838106360d0c02d87b5020610da33dc4bf195a19ec45a459186221044607430f86222bec10e84bf0ade0c3c10c8211094e0c4c7d885910b9613ec87d83430aaa19ec1c0831b0dd61bbc37b872f1a5a32fc78a8bca8cf732b43098c80897f12ec25b8cac861f12b457d8219043a0c3c1888315062e32ac6628ccd19b244fc8808cdb1db610448388730895b2bec108830f062a0c5c2c5826904ae12b46628ccd192e2f245be8c4d019e0ad46c485751dc1) (q (ReplayFast.packedGroup 6 0x6ac06f8286a317057c8614c1ba1be2e445db8c2118223db460d517192ae0a444d54d6786663e62327c64f1acd24d64a8828d126939b61df894e922f3dac4fb48cf922e39b2350c6a1119611d446746a188f21a82762c5570b55262e4ac917113150fc67628ba1095d047608e83f0961b0e541cc8b0c935b151c8464731a0fa455c398843923351b7e8c5894c862b28fc36f89f7120e0c5451e49219316256487289ac8707307c1c18c2e91ab0d748c648c391aa230c14788c688d311a449048fd91fa0a121d5c0d301ba10da0b1c2c302c50e161c283aa9dfb1ef43aa82b087c30a241f08e3314fd1c0625285aa87c324bc029873687570eac1f087011df9466e86f8c2ea2f303dc0a05177853a0a5c4f84f6d87021ade283806b07561adc7b6517183ae26b25e8cca11926155c2f34bbd8eaa005c069814296872d0c5de8bc5167a2f428b1c4af212a1604802515d8b7a0a8c2f54c9f959621f21e2c3c512c9311e2e3812322f20a125b7cc9f190e2dbc59e8c4692ff10dc2298d6a927724ec4ab828f12fd115622a843690c316d443051538cc218aa830cc3106a2303a77dced31e9d2c8e5918c0e99cb2d446188b8f186a33945ed4ef9896a12c460a49a39df6268c83088929347268c77c47eb853a0a543f54fe59fca06a41db5147a12a0a0a89fd0951b9544c60d491628d3b1a745b849b5a12a0a1a403c9b50796201a75cc41d1d71449628d84ae87e30fc4221511da0060502793cf270921442630185ff1b69441e6e18eb6a1f7194c2ea50f580ea0eea878c5570afe10da877c6470c82179a729c4cf1741350e3248d431ca5439e07e80169553317c1a98aa8a1bb190c86e45e39942178a479c47f11e5437628d90948ea701d466d875301ba111286cc6610ac54356650868e8f6f18f43db4abb864e2aea867d0950c91432601981e89fff002c7ff50c181f20502126c285049a0a1a85dd157002d42ce3248233212a13640f450a98a8e19946508648a14f0a3449d501191ae255c43a897f202225b2852cda503d1426e2858e538bfe12ba63cce530b8612ba632c3d5107f0f2c4fa446d907e11a4236884e96cb242c6a549b9879221024d1c9b9052a268a5b0cf8109252d7e5af8b610832106c6324b6198c2107463c4b5f96be2d8420b8b6489a7107420d8ca8867b134c19e50958b8a1704257508f8c0242260af84629087355c42150858a2a1922421c3d510852abe28784ae869b0d34557834515590d361a6835318f941ee3aa8f3ca0e71efc80c5071a24a09aa82cc1c3031937866f080f097932a345e483551785405665085e496572cac80a8b189c9b0bf417f81a31c99415e82c8c54a08318fc26e4e239c463e9281bd0190c86271a815c661192e18aa174c4d905d1407e3308c830ac540767c08e0484f7160413d9181095d40662d290178cbe18aa806c1e9197a1ef40d54fff801a32fa7fdc1a71ff3068c0c74fe78c8618f42f24fe3831206040d54de38cd2378a415cca1105513b625a84ec94fb29f41634d2d9c8234b27e6cca11e9d3f1612180169f87184430b8c069f6300ac7e64f9f8cbe3e163df86288d171d543454f7b82be11827bccca11e97021c4154f01a1520c1427e4ecd8c7e191c2b34683803a1a343418f9e9ab7033433e495b9d9a3bfa2ccc5991d451c8603e80791a39001660c8b8f09920012385c24f04b6409233ecf011cfa19f2067c0cf000305b400e8f4b00011c0e006800b09de356a37fc2a709f61334874456f8fe20f2c4ad444d8c02118a0e7c6ff0c9100166198c27183e2e3c6178c35039e12dc281830d089a15bc39084a10e061c2c0024f75818a3e5c0728b9682bb05747b2c159002d3cae1ed901e984704d409c8f951e56025c0bd8d3c93730a3414d89b8983b3074611838118293d765cb80c09ea33d4c8264f4d81ee1e6279ec1c9015206aa79dd0c520b53cbe6648eb4825704340954f2d82be06aa795cf951672025a6facfc305323f126afc0371be915260d38d5f19da15241dc4f19884242221f5c01b07320faa78bceb70236101a6fdc4bb1bf53c5620e86e71b021ae2788c0b51a193c1e03d81aa9deb1e0419e4d0781d6341a751cca10bcd242e751890a9dc31564695444f8536113a519c02f1c5921164228a33079620f2768c4a509f134c6698836299cb15c41378f9b19ca3c5a765c29911d13b2606686729d8f16246da4ebb89a213e26fbc4a31c611c4e0108df68ce7008433943eb81721c4a1b7c13b00b900161b7800507d5216642c89029d73346c0108f3a90930a64783483f909211dc4284839907e11b441c4e9980160162523ce9908ee11a45234e99947e11b451c48ad9ef222b2485ce85122211b44854e8588de11fc5234e6d9cda11e48394e6d921611a44834e2f815638bc1dc48eb8cc239b2470ce410bcd216647088ea8b6b3d4442b82cf10b110f62da843c9cf70b3c6a54e7399561e6a734c00b00f6015411bc13d046d398613390d49c8b040c8644e418b3612ba71fc6610a6631442b34e198cd215fa70ace971d0d38062b884b70c2614142c9873b1bdb1ac40648f289bbf02bc05980f89baf12ec20b83a10c22348438e4dd5874e30526e4c5bb0bcd1a8e26486a29b830fb42214b258eaa050201cc039164936d627984ae9b5b058430282dd1ff136660b086051d9a100c1624d838386) (ReplayFast.packedGroup 6 0x39da11ac2350cca0e3c03991b30acd09ce7928522846b01cc4d082351f3201cc2a2838f0aca3b3413982751d2e382c101803b16f90aee15d8e1716010aee1cf8399182909d626782850d2a068408f8e2f067d09ce139827511f908d62928073049e08f41828095046a38fc52082e520221b7c1df886d12860aec4664ba3872a0e6c6314b65a12a0a1236fca7f0dbd290e1bb83790946002c0f34525849e0c141c780730aaa40040618ecd0aca0a1476f8a331c362da4292486f92e6254414d886e8a4b02dc58b8a7f0a490e3e10e838f20023e64039852f212a090464884db11f90e3e039838f134308fc33c438f80e614bc4d08a431f9a0e3a521c52f212a15742af8581200232442688284871f01cc120823d0436268418285330a3a08d41a48cc10c960e3c520cbef14fe0efc520438f85ca0e3c62a4a41916e281c47789c30576225245bc299052e22da1c7d01114fe11ec73683bf071e250a1e1cd4b1d42338472186e5021e1c6c5218a4107862422586cbeb070e2bca4d0c07304e609d4297844da12a23f2211c465084611322f6c465083e1132292c5250bda31ca463cb0d118e0e7458344458afe111247fc97311fe2542495c2ef20311d4e37489068e73084470d4073925601cc18287530e721cdc04881c91a7202ec4d04a5198ee0e5c63047538cca29443a9807314a7159c2a089a894a31d4c297807313511ce639c80c2942b081470d473994a21d4c50a87391dbe0884039830514a61cdc0e4918916d22c2e58b89b294a71d4c5288a150e7201cc6c88dcf04423b7c52984fb099e3fbc182903b124129de45a856694a7013c1ae8dc71f2e12ac256cc5f18ce2c2c63984ad18d124d649a886e94a31d4c39c807311c313bc470452598be2c2c6398c690972007c2928e571e8126a62778665135123863328ecd0ace150447047398ea614bc2ae855f125601cc1828bd10e710346068867c942b01cc182892b142a1ce2523c893051621fa50ac267043619940398ecd0bcd220614b828b110127ae33285e693a713bc2af852f1353328447045e58cca17924d0c04d177926262978fcc91b723dc14988da8ea71d4c4a4c21d0ac9248649089e8927b2e240f68c028ea71d4c039830512561ce639b81c920021ce2495c07317dd0fc608c83f08e731ce40a145bf9d1616fa3a3cbe707322bca172c2e50e8d0a3e49e892b051e251a463cb0d18c11d4e03987531df520d68b8889c8f23429c43a47538a5e01cc7e642e585ca0b4c16689488e8f235c4d088c68487090c1604245848a0b0a328c1b305ef194417b473f8c623504246473981ee19e2317c49315f91456300858889ab0b344e94227916a44920adc1bb112501ce039853302b609846e3915282b70bbc039c22700e602443aa815b03923c4a219c467121644841c042278866056e28a825b1cc6056c31788c900e60724144804d02763b7c3a98fa9044e02ec04a80911ab2273c130821d1e5e371c8ab8a531ad6242c83587ab195233541cb8314844f056c28a862f00e6096c7318c85039201343a98fa91dbe04ec09b88c9051219e47cb801104c2093c7978f751d4a089c6b58380844f3a946b5822709aa3252398c98903ae26a2317c0730392014c80191790cf1135626a83d1077e16fe4e088ed05a2280226ac3811ed5029e0e48e3d1422029405390c087033a741c0443f81ba273a0adc07302b6072421f809104be2c9221fc15b08671354039433d886603743a342538b4232420adc565043a159429780730cf20044129837b00a60c9c3db813b026e01347cb907b1db2056c1a49157067a098421c433d8f6e294c1939143067a11148b98730867b3b6421f8c090b7d056e3db8cc1067a056c60485bf07ee33fc21b45bf89162bf4523898b17451456156807288ab115421c44d583921ce2039c0731d7a0ac21c0d0df08ee11e448842c9997202fa0e7c73f14ed01ce75e91830a2a27ac14491830a2a0e0480180c31ce2025404891850bbe176c0e786450a82151c26a90210aba0b2450a862f20d21e442df8e930b0e01ca164c0c3012202547389003205a15742a385410c8a324c00b824722ae294c811807380e60b245b2890b1d1611d641a8cc2839f0c9c0488095039d0e068c185150cba0a2401f8fb70692461476f81cf0c8a22d48108381077e3dac6828a50870319147b58d0508e9073e2ed84ef0a2a19941448567039e3d1c6b6860109222d944858ca919860e047454d0588ce3fac48545158cca44ec7cc85451a0a14342b484ef0bb6346428a8fb70c020df2528cea121be396c75344759ed611d481f8a3488eb11ec23a8a5084a715940e480ab2276151471c91890a1a42e41298d54a36b180445a8648a367090445a4c7998f2192267dc66519f544de16887969e7b44dc0e48d5f1e7a079a39cc25f0e713e0e2a384d49c5332847c145e39942178c30d86488ea702ac89d8f9923123bac714863f0ea545fe8bf8c2ea36313d48a190aaa307199427a9182a35f3a5c1b251ad8bf21922296c52d206d46a607b80168a2b180428a84af06fa35542c1800b142244e419f519f8afa22d28bbc1031c093cd625c8f350a493f4e60581068a5b14b42dc89c69a5b15042a18d2c9c2b36940f248a39c2a3f4a448d17711220a64451445f82be117a8cdc1a501021ef2468c46b08fa234206fc7bd002e))) (q (q (ReplayFast.packedGroup 6 0x38fc039809904ca04440288139026a03dc00b8f95044201dc03d8d1c8223159403984f50132097c132911704aa3b340048faf00a902662b2807309e2371c100805102220de410882190132093c09e813707fa3e5400b91990012413a1fec493012632f400b848b01ca114c1fe822681330de410c81111d9a159404c8a33040243a4039915506ba397c028835f09e213d41a1800903a2124c1088f1f19b6423c2008c0f08661aa46678397136510ce60e8c1a86f304447668565013228cc10090e900e645541ae835f09ea00241bc82210596096c1768267226234342498c0f08662d7c67189b288670aec1bfca2d079620da1bcc1111d9a159404c8a33040243a4039915506ba397c028835f09e2371c107837f027a0984662849306f21eac219908f08021d7400880e109521c2a219c519231612aa1bfc56509e213d48988d0d03a2124c5b48b17211e26cc4678c6e86f30aec3a941d1838636fc34541119d9a159404c8a33040243a4039835d1cbe01441af84f10686371c00481110422074413085a1044e01d41bf41d1843208441c7824f086e35ac0e8822707ee3c9c049801683a310dc6b58409024a155466d807512fe3bb48ad80cb06f213fc0b283a9000710cc00183971e69000e1848b6f168607440018b3b16ba2e0c5bc8571097600a43514003910a000c24c84bb0d0e37b4629443388661324291800316b62ddc7008b408a471a1c344866f0e5e28645cf8f69194513265df8b9916d631f46218c8903a2000c18584c90ae212dc6f44433990e2dd465b8bc5189615c47718d70822310247668565013228cc10090e900e64554028835f09e213d41a18dc70aaa044413082670b4208842578db709fe082c58b80170d1626cc8ab843318ee3cd463041119d9a159404c8a33040243a4039805106be13c46b584370a460884088813d198a3a9400b820b1e4e12ba291c56500e60d7c21b82011ad613c46e3820f05da148c79382268a47456c6b542018aca026403984f51d9a371c004805500160804127825b1f660ac43348cf30df2393c2a0819f012e4092263cca9195e106c5b944c3990212865e18caf195a3804624447597fe09d66198bdb186a38045da4201801215940398ecd00aa00b404c8a3309ea0a1413a821904010f0e5d18a50871f10dc1358ee71ea635a213ac565013228cc0048055005a3b34142807309ea09d411082e10f1909d61078201a22e1e32088c20f04d63b9c1048fde81331594039835f06ba13c427a8ecd0012151c7ff8d9f1e222e7402a80110226397c1c78d9119e21d845b884af0422083c1008099034e068c89882471d520394144826107ee0ff47b08b17100e09d4088438f85422df21c2c849134a0a4c506437f8d16025a11ac6691a51085603b8e68822328dc4838a39022228f2077cf4d226101ce2b2800900ba0854004856500e603bc02e8a330dfe3ea476f8234865b1ab43bf423580ba455411a812517de093c09d826112be2f6c6078c35167a2d4211ac95f125d085633282ad14a503be00480e98a8a416a039c0090a8e3ffc02c40699a76291a004c06900e60024332915c80d301cc034811f0236273c0398069001213d408f82351ba6016c5084069801201cc11a8067854643da004c073001208d4033852f0659019e0048073046a3b347ee400981d2087410a80e90122025411a8073071e398c3de837f0aca39c46e38ecd09e20b1419e8287051238fc1e181e71cce00242df86851ed61b7a004c0e906fe08540398091071e1ef411a8ecd050e159427883c31d2e0d8c702840903ce399c0118e63067a0d0c04a902904da02dc2aa8c8b15623264622830b03a60844130825f1782326c5b68505070a12dc7cd85710032033464686c30d7e1b04810868d00121cbc250856701de01a40338523098e130c32581270c161c9a1e1c73901d10dfe03980e901221ef411a837f0ac90e3e10c80e8867b1ef4141421581d2087403980e9017602f404882150f7a06ac7318095046a15946e38ecd1dbe3ecc06f828300b6005c0af89ad1c5a0a241ae909f02b203546b088eb142a3cbc8ab833d071e16fc1c08474871f233c64a421581d202f410f8565046a01cc7668fb30176024410a8e1b1466037a074c0e901850c162328463083e124a074c0e9060a14bc0398235065b42547ee430581d201cc18282351da63f72074c03f060a08d403980b70a4a15947cb9001228642d43db851d0436084c141828704be3af41a482c51c360a247188e971ace369432588a3071e16fc1e18b1519162db45e089f9112627d447687a3065a03a400e867c871f3e5c16290290d0a125438f86db071e351436fc3bf07a10e761ce839516251a1623e847b077e2452292c23500e63edc02d8eb10f7a3ecc75b8ed30b823242218c017172e1a121c7c3bf1a96270c503879711dd0c1618280c286ff441c27d4305860a14bc800823500e610c41bf838e88630c142979001046a01cc71b838f946626d21bfc3050abe157446a8f990a5e14cc8008edf046a01cc7038e8f1c26373c05481df2166451c25785790b061804144849108622bf44678ccb06290c168008f971dbe08d40398dc71d9a0a1c7d9828309a23cf44d68e3105121be44758e0f1c36285471b820300b6096c12f8261095e0d745ce858907ee3a541fe849306fe2bf418a82758b7e) (ReplayFast.packedGroup 6 0x10cc3a085951dba184c5f044338de60c6c57b8b4b02da1a0a205cb0316b22f8c3858c16878b2ffc57d8c0f17b630d45a8830b82da1aa216dc4a509ed0a362058cd0819f21b4499828d129d022643282cf10e90006000805d016e0b6c00784330cf6084c02d8eb1004600c40168591011216942d3826904ae0c94067830b071f3c3c27c430b981221f2067caf317d22eb45a38be717a6007c1858d5a81130004193800100ba033c04483491fa50226067825500023ac421982db00b600b42c880310426017433d80b70b96003c20485e92012022443e8069218a0f12044caf3175a2fdc5f38bd300c612ec00f8edd011219fc39e40cf80023ac421982db00b600b42c88213043619ec02e80b71816003c135838f11c613e4252824b1ea641343d580cf110324d444089a505221f32067caf3168e2f940678bec91c710cc0008eb105b6016c01685910062084c6fe867b18122482415cbf7168e10745f3438f8866086c0008eb105b6016c01685910062084c84e838e88670984415800100ba302c7db82db001e084c02d8dfd006200b4193825f086613e480484a3094a394c471907d12be431451148e3886e10e420384830a6910ce12f82a3086641f4604898d12ba26bc0eb8b8e8867084c127825f04361424219482b80023ac23bfc2d3137d0f4687f83d103da30aa1e8cb331716104c5c641cf80d224c2000c2db000219ec0e790bf1dbe0b7e7c090ca839f000416d800f07a20b7c2d285a70a6a128c4738bef1c62086c13482570026073c3bf478186922fbc87b877f892601a437488ca85bf0f4416d8001001e17a48778dab09e6431480082131c3a28cc2c882df095220ac29a42df842612bc28682df06890f4616d83d10b361dfc2ec85dd230236d23bfd17b06c1154e41b83df14750f4616d800121de17a40078dab07a228cc02a802d005616441dc82df17dd138661a8c0f082e30ba1e8c2130efd05be04390528003098416d82a30aa6084c3b68dfd049e097c10d804f0556003c00090bf1dbe3eb47cb9001069243144728ee508620394702841f0dd2243446588ed11ba24146a488d880030b6c2a9821304be086c02782ab0512003c83e80010bb617841a491811b6a05bc21b90f107ee021c772843080030b6c2a9804f0686003c7d6821b049e097c47585cb11de41f410982ab1f2e0d2416088e5027e0b9427083c91dca238c05b878108620f4406588f1122a000457b4915863619cc375816d059a1ac46c48af891e32d348188b4491df2fe46038b491f462f52472c5310bc7197c2f1416f922e05bc483479b8f3614d2442c0e31dce081c00b455399620b6c151800f110a36ac2798d910bb6177c2f0821b00aa093c1098dfd005623942988cab112e18b42c48f93076a154c2bf48e59e1612ac6da488585b622142d285311c5122160078f0f11092246472891b059e23c2442c21305b60a8c6d38343001e0154018888485bf3eec69d80a085b70b7c16d8ec105be086c16d8d77049e097c0e68f9720020d240628f75191e2e5c007889091d723ac60148919d4a1ba441f42db80aa00c416f82db1b62003c889805d04262242475caff16aa05b46098bdf187e1aa45aa48e395e22cfc5d5870b176123567e0916f07be3f02467cc4d0771233657b801d16950b6e10982da914725a41ef87f285b7017416f800f1b62086c02a825f049e00c44488d7905b62bec5da8bff16a22f6c0b682b511c522461a188859dca1002434c959143e139c50e48498c86191426e483f921a0f24482483d91ce387404385348f2f0a6c4bd478f912221a22f7ce8f17390bde49288f50bde247c17b4787921a139c487477f9b6237f23bbca3d12ce139c51d434597ce2e1c5f48bad068a2faa3b6c02f1db202a46ff473983be12ba1fec7bd04fd0b7e039800f05be0ac427b84d1095613341fe900111f90de6273883c85bf098410d82b1001e1ce429890950426097c1bc82df010e46446888c3117fe1d764ee894109ce0ef239cc21b0562003c3358213049e14d4772918104f22e3c6188c3517fe2ed45ed8c1f098212cc15a85710f1d1c9e74b84db0f0d1c2e0b68ec88a0f17042e28c911da510ce60f8b8f181e2ed46188c3516a22f6c5ff830d0a0e440426084328dbf41f423a46c185c20ac235bc1a103190fae1a983ea8d5f06bc6834345868a3db2354c0211e291a8e23e8e848d1f10743bb45ff883a4262122c5ff04891a260da876c8d0b1954431462f86b640f22a0c35d1dd5149600c8ed68a470a4c35745098a1a448a264cfe11d0d12ae2848ba8893320fc40e407394fe2fba007c073043a003a100cc91116a1372007c0730a5e002402e820109ea003c650859b0d1d10ce15a86a4840301cc297800900ba0d0c65882131b620154733803106f60804200cc19176a307c35b8b8e840301cc004852f04020ff47e886691962017402a8e6706f6098412f824f0802450c3db8cc1073216247be8382880314cc2ae84f106be3244878862e87fb0ac484a8378870f2bec1c38c1e8733303c1cc8afa86f30ac46588db11dfa23f2100c00900ba32c41008edf00aa00bc8a59143193a46c43c64201a296002402e91b100e614bc1a18cb1042636c402a8dfd1cce00c41bd83610402157c2ae84f122c61cda100cb0917d22fac5c386b71759044614e88248133347c0ef8fde80e7)) (q (ReplayFast.packedGroup 6 0x215405e80bb009e273c06d809100120f5c85f878b0f7a0cf474085c51e8a1e4c7188cfd1efd037e0008855017602f4027800907ae42fc1a182b104ee024410b821f218a191c06f421f9efe358477e8f2c842f024415880091c0a085c10f879b1dfa037c00b8f052236171444b89150706100213bc00107ae42fc42a804f01760ac405e82770356057c7ca87931e8a00244a748558002015477783d710aa003c0008055005642fc0e382e71cea19042a483b9129f08747bf485590aa003c02a802f005a1e3413f825703e5250e32390dc90ab0f5c00088551c0a098410e8935842211d6127840908e9215602a82ed1ddd1b7e42a83cb14a90f5e36f800107ae02ec05e804f01a6273a498c0211bf11b7e1eb86df1d82098400083d7009e1b7c17080bd0176273c06e80db043a24c233fcc3d0cfe2f7a499cc33072e303a36fc00107ae02ec05e804f06861b7c4e780dd12661cdc5a38bf317ce43fc01084b506421bbc10e82110e5e2fd459b8ee1175924ce4e7809116fa1e7432385c51c62084470e46df87ae000405d80bd009e0ac412d89cf01ba08fc36f8261126308443d584748dbf087400043d78002015442683d70002015436f82e31ddd0f5e1eb800100aa2136777817b030639d21ebc6df0f1a1b7c0008055005e00b46d48cb104fe0a1434a8647043a084412b8ed320fa417c86e8919147a21341eb8a588dbf000412d8261043a093c10886de924f2d245fc8c070d522f522a1c54309b924964668376923f303c48dcb51083230ba48cc4370872448c2298f62922b1ef474081ab02a21242434c869149225a4272896a91e3338c57b8dd5182123ae891843709520dc420348e7a1de3fd2471c663235923568ac8438919b144484247e192320f7c3f0424984920a1a41ecc4d21891a0620d86808fef2334010801f15d11dae6ab883b079628c2371c3d507a61fda356c96512d20f343f945ed9f123c72226d0b721490e1e1c384008863035c82a4399876a0ecc74a81a303521daa17bcf27086d0ba62568e9682df1f2c1ef88ae800300040b782ab98660e7c57d41f3a0be3a420b7c39911aa07cc7608001064e42fc76f90cb1f02003c0b790c51f2e013c109821b0556238c29885a905d23d5c24185f9200e18b482084ae85d310c4586879d0e6d0aae47385350b52417c4f341f38732086c10988d51f2e093c160825f04c20a241a490bf001e00040b78327009e3b7c865851d03e60aac72a82e911ca1d948148ee50bda124437483d3027e0bda0f9c8d5001e000480081f311c635dc298844d056107ce144800f00020e6410988d5107a0d2485f816f218a00fc0ea8e3111ce3b6429a829f20520e1c52185f91b4a192c35681f31f751ab635686e305f628123cdc3b50f360ee246ac399217e3b7c000832700aa00ac658821b001e432c46a88e291cf128c4738e308f373b9481a8c5c85d30a8c76c82e911ce1e6a471cee5070d235646a903518ba0e1a46ac3b91e8e0e1a443c65f202921b60b685fe8f2f197c3164399873200023c8c3d3063d1e0614b828b110d1ce62d287338cbe3a8a385c08109211bd68b583c48103057c231808121751a3e8ca8e948d07021c8c8467f987e300c7008bb88cf7121c0c9430b8616304c61f8b550d1e2f7a2cac791106912b6102873885af0bbc81b40cf8b7a2df2000c00105ae3b7c80e80ce88172fd45f9870b17c9033e067800105ae3b0476f8c3117de003c02a802f171e07b4451431f863e21c43cb8952863f3efc509430b83da2e145c58b330d1e2e52034c4a309f10006034864105ae4464034830b09960b5c000800f1fea43bc13389611c810c2e03482d71f7201ca034c06905ae0c7c1858f0100b90c2e034831f05ae444c000800f06ba0b8433d82e315660bfc86882fd19760c2c726863d1962067c0d190250772235412a825715f630cc5a88c3517fe05b43098926863f0b5c18f8ec100b90c7e16b836100623b0402a406980d2017405b82d70002003c02d803112be0c7a034c34305ae00040078069016e16541ae831fa18a102c5fa8af317ce12b400f84b9063e2da437a8f711759165603480cf20020b5c7c085e90b4a09a412b82670f01102e0508a05052e3eea067c2d700e501a616b800f08162fbc02a8db1006200b40158591077201a43f98fbd079a033a219ce9516d1102e53f830b99620b5c000800f00aa00c40158361095a0ee465d837a85af000412d825f04c2093c16b85cb001e19fc6d58edf20fa2ffc4af840b061612dc30984330e821652185cb01182a2d5c1858be08cff000412f868305ae172c127825b1de219fa385c559027d1a0e16b85cb0002093c130825b04be1c2c72a892b001e1a0c5ff8c3115f630d45a8855902da184c49246838b961c2c0b28c3115f62f6c61a8b5109621a0a385cb01180a2d5c0b687328d071a0c3854733987a2c046208b5717c21a0c259870a8cff098483e867f0686461c604467f91de23ac2058ef90cfd1c2e3a08edc8a4f364467a8360878b3d0c1808efe85af0b5c19382d704b6093c02d803104be098400784fd18120f1216bc25b00021c2c76f824f04c2097c43682f517fe2bec6198c31186a2d442ac861302da149c16b86d90e6521b61308edf056209b46198bff18622f6c61a8b510ab23e6c30991690d7d1c2e12d824f04c2097c1a183c48cff) (ReplayFast.packedGroup 6 0x20a2012c08d068600944748a2500121edc2608d8f118e2c24233850d08b2086c2998213222e1fec16387ed0fdd0096046855d0abe13c447088e9004a32423f6ce7b0fd923a610e808c91c3084c04646f580fe1bd244ec7ef22fa1fea437c5b11ecd219e2828e488adf3cac2b744c18012155426087f28f8f06a48cd44c18f8e130405c8aa722a22a02260ca63160e006c2608aea8f8f2aac05c8b0e89db01e40d544c1898213b22c0c5810aae09aa276cb0f09da2c1a0dac3f519ed03460df81b50f8100965f38a95170e1d1c5798bad061215fc2c0801b004a363c5f680d117a51de67f88fc505851a265f7914b0f1d023604685648a7f024c64e44998f7e421a044c08910cd0c6641a83190709111648389f7059a275a1d6ce53095e3324222411190de1de43e6829d141902f605e8297022102f63e382990fa10236046853f017a05140818e05075910a62a385ee875b02346e180bd028a09541d68ecd1b950eb6046828f99ea0d8a046c28f09ea0c9c5f7828f19f602f421481450b9603dc4d481030952366c1348255171e30d45ed8c0f184e09bc04643118932025a147c0bd028a040c702828f17de02f411a8ecd1c6624bc6c68aca851f2fbc491889d017a051407f80e71b0a13c41d682351d9a38cc461893b036a11fc34487170d320c4414788b785ba3fcc6b78a7c913b269c05e486189ea0c9a05ec8e1017920d654c81eb171514fe67d86650a7e3b342b38d97200a467c2f340bd817a00248a58bef0f1e370c49183db112118ce07d8632817b00248a58bef017a22443e9c3d514fd126603a820b0a3502f65f7892322961cdc27880091d9a38fc41a900504a2095412b81e71cce02f21a5c34b093102f66198a9b186a2ffc3628613017a1f4a41ac5471d1e2df40088b9c8f03151c67c43ef8b420fbc21b4035806a0ce205ec3cb008622dc05e45b58b6a218444e82cd111d052e474814a8b2b20d43c085949147144c72044298cca051408c85bb227237242bd91b508511b8e37188a29257068c6c34925a2921fe2491cbef12432a6c0f58b8e8d8b2fbc3628b50922b0ee40598e2c91373e442574895944a226c44a8a8291ef2ac40f58b9a91df25643f8c3d50fe1226e0f681eb15b522560f881eb174922463e187f905361fba0f7c1ef14c207c40f58aee90ab1344895484da12a0a02423d0051b2d207e00f889a8f3705b4389478d9d2e0da228bcdb50a27144c28b8d0e83df2c3c53181ef15d51db680c86430f4d1b7e74b836289b3357c71644439a2a33d4220844309b214aa090d0f903c63a5c0f2812117411b0626784f88d6f31341d9467f8fce0f7c491465187be1fe21f0c2e5027e0f84273814a88d311e423b84688bbf4424161414b829627241688a168bbb31ac7b282c088eb313c66e86a916fd10fe2d28e551255102e51089e905a623ea200c9df14020b3448843d787ae224450782d113890f9e169865087c30b9409f84e711d10f5e44882d3059a27821d6cc9705de454a1a5c3d5077e207a13bc81d079a27d210fc98f0ff9085e09f83df0fb5060e36f83c907be211a0bdc8cd095e0ccc492414b91d223da095c4e70e19037e335918081a70c0424740bd8f8e0f2c44a4023834a1ada000c001001e016c016805d01a6097c758825504fe02f413282fd04d2087469e817b1fa61024073814b0062008c004803f01be04ac76f8211201237f479d8f89030504ae01f800f00ba0024000805b004600c405e8d3d0296034c073817b005a3f4c204821d04ca097c134825505fa3ac413f85e901bf13f439b8be917ee2fcc5fa8be517a60d2c2ac86130ae227bc45089b1068e419c1d6812a81a7003c19380d3001e0174000805b005a00c4758895f043a086410883e71bfa037c0c1c59110fa2cdc49040df80020874007805b0062257c13083d681a7003c193800f0002017400484fd186221a4027c21d1265003e00080df06ba102c0c1804f01a60d7c1a1800f09e617742ef85d91c82033c10e88cd1b22085a007c0010176037c205800f06ba0d7c1a18cbb05b613dc55988cf099a0dec10e82190422098460e90d107c20d120c1c00100aa00bc0c180df01a60d742ec85dd09e60d7c1a18e412302233410bcc1d042210020c1c0df0002003c02a802b06ba0b6c467840b197600bc1af821d04220d0c1bd821681a7000406980bd00aa10fc0c18eee81a70004205821f087e034c13b884d002d10fe00080df06be0d0c10e821904220f5a205c09119610f5e6078b51186a24cc5ff8bb51866008482142df82be119213bc04f139d087e0d380bb1ce9085e60e840081bf000406f821f017a3afc06f8277217e0b7c13b90bf01be000410b8e05043a086449a4277843e0004048804f01be09dc0678095001217a452585a5043a086410882570586102c49981ce84ef097c10f80df009e0d0c0008095017602f400485cb04ee087410c821104c2093c4778e5520fa24ac161867f092604fc1c083838ab230e213bc5a7087e10da10fc0df043e17a402a8031042d087e000805500620d8406f8cb1012e0bb410b82111c0a087423a42178b4e432a06fc00110aa02f406f8eb30002215405e80bb07ae013c10b86c1139e036c5ff8e0504c20874108840904e9085e14f80df8002215402780df042e1e343ce89ce842f037c0008855042e08443b642178002))))) (q (q (q (ReplayFast.packedGroup 6 0xa41a340df8992037c12f833b1c6a1e343b582db21e6233a264c33b1566037c150832709923b64347876a899333d41b443479862306461a8bdb0ae20d1a0f0c2450bba078425743b78e563a5c421424991fe31341db40df84be0cec06f82b109fa32ec27b8ab31fea43cc881909523221324702843512fe0fd44d6876a81bf0cec19382490562037c00083691d2e09e6000878c81bf14d42879053045e09e406f4391962a32341c88c9484930cec193800104921e3683c86e28493263c00082b10f1a14c410982491c1624cc1b440df81be14d24d2cddf076d263e702833a90db0b9464a48499bbe0ee216ccbe3185a2eec16c8c24902f2ed45ff8c1f17b60b64613431986322092360cf0b1dca1adc3b5433b8676058c28384f70d82440c30d86211f211b060b1833b0a0e13dc26682db1fea00048578859027636ac10e91030a1341f43b588cf0d6e02bc8c8850922fe154a0b1c33b00024554130821b067600040b1804d027a04ec4d2886d0d820874109824f0a6a340c6628c091319058e10d833b00020a84283813d134a21b43608f0f1b4e058c604821d04261e2477287e5164621a20b1c33b00020a843608f0f1b4e263c19d89a51d32025c00082a10d823c3c6d38507026e04ec4368c0910d2205c2848a450426093c0b182b2830b2124257417d830a05f469e49afa2aa00024d2c33b0a0e26924d6c8ff07712696360833b0686098410e8213043614d412f80010a1645541278125027a01443bc8cc513560f845ff486d90da1b04829486d8d820cec436885900623c3c7728ef490db2694156886d04c2269419d813b068604f409280310d82455410e82130436093c6628bff13560f8468185349357304c5aa8c3f167a2f7a4d3ca2709ce28a24d2c001067521b681e833a90b3014c00046c185de087419d80010276216219dc86d15960cec1ab886c867721b41a186c08163424405880b50675268675a8406923b1084774486d8efe21b2098c1310f8121b6255886c8a930ee42a48ff890df0edc3b547e7834e0eea3bfc24f04c2087412f82ef0efd1f5e8b08efe89ab135414641318fce21bc3eb412b8cfe195409589a107be06dc4698131123904ae09587d493430f7c42f47e58f3208b23f1c1c7198904c6021813082571f8c3e0812b0fc9153e2a78e9693170ffc3d54869931621a45c9499b83d200cc67e498f99e214d24c6c2b317fd262678f8106881f2d3c614840f181925fe2528d691e2d205e83e88168f4305fc85e45ed8bda0f4c3d0486d843a21b24b6c61b0c42167c303493f95da2cca421c3b5076602cc53d454f9c1624fc2a7908304591dae421876a92cb1224688496187ae2ffa436c0c310d925760218a9a90db0dac4364959834e068c0c64249a35609224a7c36b19cd035e117854f045a191c322879901ae40ba49dc79904611dfe304877e8493153c11681a904921e62436cac515f6463c60748598c120984127877f97fe2d445ed8afb186a21b460743859ea63ccc1be42b390b20e143bf82b305a2216249ac1e31b2e376a499ccf51fae3762448c2c1034a22422c2c4bb0b0923fe0578d7e91d32acc8d746198c821862470c64109b915d631f857491bf3adc15846079b4a225a2c1c61f0b06181a461cd3106d5225646f89bd05a2267a43ccf0f1dca07ba41ad00f0a9520b67c884f6902f289c1ef882c8a1b143464a462d8f7e18b23a6c5f9232d161603183ea89ab15fc6d0428d851a332a1c2c4d513e50a36146841707090a361468cae8a1b326c20b8c80898318fc26044479ea6413416182c10b061d321e0c0e10781058e16182c11e66056422a84471b82190c0b14507855a0002255c4ab0a691306321864718f1116628690c2881b0a840004385881a329a19fcf511dcd0c6640b82cd0fcd08d62488f530b7d009611a8879004908d62c2802483df1804232402589823ff4012417b91b6230a046c38511fd021622c90c6804b0094299808c804b130401281ef046a0cfc4d9817b11d2002418c8925118602145954319804a130411a81ef067e26cc0bd8fe906310cfe0bd802520fd07be2838e3282f705ec5f7808d098208d4004852f113a22544d9417b804a130411a88e903de289441a8933042614bc10d889d136624bc19f88e1048a3d4c321863d092208040bd8afc926708d47698a851c660e944d9492387b61fca46dc8db05320a2c46f48c7929a25b4465896705a6374244ac3d512491496066852491131984641856681732bd405c8a96804b130411a88e9004a231c71f8889011a084c10d8761124613ec6488245067e2252491c4f1099e2b2c497488985da222219fc33f11ed238682882c304aa36ca463ce330b8213346488ecc913b425471948958a5e157c2ae8235001213c48b18ac5124a2272448cf330582069c6b1488981fe360a19fc14b1d960a4c46d8f1b13550ce63aa8da280ef01dc783400b86720cfc00580b318ba0eda05ec0bd11211a762d48d3489831a742608879931202323f7cfc718f6185463b47ed8fda0a5c148899a8fdb222414588788e8f301c602861118011a76260858593a60232260c009004a13048a58a7f112a0f5444844c189820d0c046855d0abe463456544c1804a452c3c78737011a13c42ae855f0a5e32448b19095219e161434e42c780de43d2012caa911d2363c01280090e8e) (q (ReplayFast.packedGroup 6 0x14bc109808b066e117406b8423083d117612a8103125644fc7028e0d004a365c3164423a22e04c220fc08b17dd0cde09f80d7043a022c88b8145050f2fbc56280bc82631f4c05e408b827e084c12f808b043a362c82c824f0582378c098408b827e022c702825f0a5e087406b851d050e0ac484a878309e2157c2ae8d191922350c562857f0bfa1eac2368422850f022c09f8e0504be0874728866909260dac278855d19222b148bf857f0f5620da0c8c7350561022e1098287048a1294127825f027e14bc10e80d70a3a06442af855d0116425486790f10afe17f41ac843505b2008c4ac88fd1c1a343452188168117137c14482b11c9e394470c90f1035a068c21a83591a1a119c562808a8323450c3db836b0b120fcc20f8ac5032230ba143c13f192213c4143833706d10a1e09f8c9109e222d4127825f043a084c06b91430f6e0da439a82c30e4e0ac4143802302632b142ee8bfe811704c4422845d0caa022c24a445d900244dc405407d88c23dec22e807d1cce0dea0c8c1911071108e40988210f6a213a19fc3bf07aa2102187cd0d1ead0b662488f270a29064623d846b10a1051e27086e922fe241a09fc0d7001d038e09f83df0bb9037e16c8c0681af035c0a380e30a62197c06f819081c70cfc07183590d81038e19f821d084600a429a850b09e63c2c5578ee501ae038c0008051020606c46b591310e15038e19f821d084600a42798f0b155e3b9406b8363095610dc0a2826b01c63a5c1878b230a96073a255c0fd0991108e2558784867f037c2f440d781ae051e29790d481af035c06fd1110051035e06b85310e65035e211833f01ae08740c980de81af0cfc3c285cb0a3a17a487784f30426087412a85df015a38141a184e101ae22040a383d71a022fe46038c01103e2f52056c5bd200a02b419e433f867e108e29784f51942179219fcf0f1e16122c79f849308462abc43c821d12b233f419f826a88473cfc2458f0f1e163b942f48bcb084642b43b545878b6a010c2ee458587aa17720c8cca10bd613cc2cc4147838633bc0c88051028d160e19988ce8a971f1c2c8453b9f1217b2067c2a3019d02ce0598e6a8883170c22045398a16160a0dac4850369108e300842288d324f45f2418d88d23d520a9c18d1d52360c0a9812a8a1f14e429d86a688071adc1da824711fd0cfe20190f9067d037e06f86e90fc114267bb83df137113b6320893a866b0cd44d6417385fe45b417e412f853a04ba06bcbe515e62fc40b980d681c7038c2c3850888b32bcc5f68bf717ce46745f543eb96b22f8c0668b590ce6305a0c8ccbd03210c3e5f38af3175a2a542c28bf6838f1f1c14140d1a08e208a040c1bb01a1018e22c84ed18b9003e10e8081001e00a40e3825f0f1206340ab84591af23c2c264400f8102003c0e18ffd01fe014410e8cc4801f018c040830f020a381400743a3894a1704802400f85b6003c1b54063801e0c3c12a8213043a02040318d9d0c12041470280fb02ca225c28483a307d61cdc7138beb15e62fdc5f38daf233a2fb2284c7990a9608c21f5c00f07461cdc88f80d717ca2fdc5f382d51e6212ec36c8bed0e863dba1d1c5c511d20a02031c08105c63c2c1878081020a381407d821d04260954881800f1dca0e8c68f873717ee2eb45798bf3152a2f9c03184b307d50e8e6cd8816861f02040b2826b043a45d459783a30c12259433d86250c3e3814826882d0fee1eac0888b4717ee2fcc1878bec8747440c0f9427980a233120f5c46b117904ae028801681af2fc45d68af317ee2f9c3d680630746007c376408181ae14d42858ee5043a3c2c040915503d60a2412f876b0a1e1b04198832b0dd204aa0f5c0d720a63b9404082fd034621ba06bc08104f2444a040c213043a00a406b81eb220614d4772850b0102003c362905f11620f4c45f4081901a417c0a2814300a2068c3bc80810bc2124452e8c0083d7035c10e802903d6003c36285090dd2189430f882d20be186645f83df0fa1142642f83df0f8107ae01480d7043a07cc0a284f71fea3b7c16d84cd099e142206bc2550426035c29a8d03220600a430c404b83d6012a06bc21304aa087401480d7001e07cc18ccdc509ee2acc7fa84cd0502464439b8bf117ca2bcc88f8a9502e623143ec804310ad035e10982551b8a14c40148103227e381406b866317de00a482f8e05043a05ec4d9808d09c21b8c312861f1c2a24f43d283188cc713dc7fa82db099a37346d08663011a2fba331d1910519035e06b8f4d156618b66ed8dfe8c332ffc2f0d05f029515d64d98be486070a6414988028133311c04c8d1484f300a412f833b04f2093c70286190cc60c0c0d181a1033e18b4252857511c614c421a8dbb080e0d1c437427986763df401486630c3e20b414f82a90426093c18181a30bc2385413c45e1906a08c2220c3370881177641387db10320b343f4427784ee27f2239ca35120a11cc517454d866615341d940298bba12ac177833b0052177425585e10d1e18b427983268d1f00a42ee85db067614c430f824f064e3df476345dd80523eb44728f0f05460df47c385070f19143e8ab84c984921daa1bec5351e1e3c2c4cd8cf081bf2d4461a841b185d00a619d84c901be0c9c1af862f0686381412786c1081218243b583a900510d1e00880e507ea0df2014cb8f1832) (ReplayFast.packedGroup 6 0x293a026c05307ae01340e4807b177a004433c407b839206a40a180f7172d014e1eb805300f60c941eb813b00a6013403d81c9024a002415080bb055a273c06d906104c20cda150d06107ae07246bd800900a60a8476c82ad06760fca1ebc3d701ee19321ebc1c922390ec602990ae8097326c6458ab1188a3154640804b17350cde4d5907d066d0b7e56782de875713f419b808d17e50e1e5a48bfd08262fe219bd03320c6269a01dc03b002d045650183c914150386260844880f701ec070804d0392045404883d6822b045403d80e1017601340e489cf04c20eaa0b1c3371541031666f80c5196a12dc65940c589620312070c07b012207240818b24818b12cc65b40a79a060e1a052c4b70a52349468d407b80f6029c062804d039206a405283b0818b0724062407b814e04dc03d805303920024647853a80f7029c09d811504c210dc0708ba700f6002408a8053215e058c8af43f3857621a21f8c5a3202d0fbe25d8d2087af1d541d8c0f902850e564a18fdc872324b46fb9146822b040c08a4387848a12ba1bec4b70d0104560e4837d0282045408989cf21020df60298326830b0b14899818486d711d460a43618352039447f4341980230ec61c8bdd1c022eda16cca330dbd087e64b8faa82030e5460a40dd9fda3332040cf6b103901f647988f88073020443d4003863213c412f8437000600e446a8db700fe3d841fb8e67002d00e612f825b0072000c1088101027e0c646e38ecd054213c424c84f509be10e41278b1722ae0b6445a8249095e159c3fa8205100e192c4228523043d000e09f80391d9a0a84092825f086e10e412d824f0aaa10241a1915f00fa235403a8eed01ba358475a912d012e246427f836307523b640b280cb000501f609f915f063200e46e384f10932097c21b8439049e089c1fb83410386024c03e42e98b0e0b9201cc25f0072235412d813f00020d8c59680dd91aa10dc21c80751ac2025c19883b111d6062406e4039863213c424c84f504be10dc21c824f027e00046e3836305d2084411383f706c2024c0c481810072005a1b0c4f1068304fc6e382271d9a0b6219bca87152e2a8c7008a9285d300041b18ecd04b6097c11083371fa2256486382e8866f126412f843708720bdc75288b504921be41744319827e1592080c101038609e2174c2b104be0c6417484af11fa082c77e431989520fbc4998341023e23f2187cae707422b8a16fcac7157a0e4c533422f9c1a4324117425382760002123c10301fe124a0f7c00d066904fe10d800e80fb005c0288b24801f01f4298800f027e091c007807d03de04fc12986210c3614c489f889d0afa181a129c07d03de3654299813f001e189c10e826903261ba40bd8bf1168e16a470287e108322f9a123c597194213cc4e341ef80fa003c1348627043a1ba429982612096064c00082130a6216944b68257109a371418c8737144a447c46241e397d62eb488f867682a7067c0a140ad87ae0f84615407d83c6003c702826903c601f40078f0d22223c2c7878aaf1dca414c09f8257043a02b41be81e502a645d43748afd11da232c46e90e511b1054e0f78153092508d647b8be483df3b945f78b23039d078e007813f00fa084c10e82570b4e3b9429a91031a06078c2128ee5102d078e4618361000226bc8a08153125a038c5918574826318fc470407d801e04c403e84f50abe1574762407d801e09a40078131027e14bc7e687010b5638140f780010c6a01440f48ee90af2445c0e88493042601f4122890b10da11a461483d68263003c123800f0b4204fc11a870502620514317805122860804297821304ae0cdc89f81e2826304fc2978fcd222e04c45f74235801e08d4123c4f104a508d609f852f1f9a003c0f7800100a204942049117068616840818c9103a2450c3db836109b60ccc8748247043a1ba40bd8234848f1024210849102be0b7c6ac8e61046a26cc3fa858508d108d65f98be5168e2f9c57987f5108a138c3cd41ef804a07bc64885770af234641b541ef89e2136c1b3414788f611f446b413f84c2003a06bc91d01c9022e3808ee903dd003e06b808b0a66003a045c08b027e084c0a38245061e13c464841478116000410e814702a604fc10983371bc614bc06b824709e23b7c2af835d0aba0fc48b182350206124c1c3850d011a0e045f8438789aa0f5a11ac26b1fbe08d20a9c1c301fe054a187c00100a21edc3bc4247827e022c0008213028e0cdc6f1852f01ae091c12a81350206451c70284931db2178482b850d08d225ca123c13f011600041098147066e01446f1852f01ae091c84a8d7521d2068c74b8d0d061d0cde0778e0c848f09ac77380011bc63b6411a8e050c5e10d48a187b7092208040af8465048e005c1b9830f8bc2415c42242358f5610dc4b04147843a084c045800100a204fc09e813b049e3314182823509e23b7c64882f70872051a17bc2f709250c161608f331ec908d6045800100a2087409d813d198a093c09b840d0512084c09f8de30a5e08d42a387611c1a382c77b893b19ea069c0728ea50a4e1edc182830f192a43f41c88472861f16142df423581160004028821d027604f4662824f081a0a24109813f1bc60d0c76c91430f6e08d4702862f040216241fb83f3002e0e1c03c830e846b41f45ff83d70b0a08d421c408b827e))) (q (q (ReplayFast.packedGroup 6 0x2c420085a50a3a14cc2988941110e14f426f855b052e0ef21c6c9dd0216217415fc04d025f0f7c3ef410b816210041ef87df010e0f7c3ef83d9079223ec4829135089e2422084c5a50cbe1cfa020c15b01621004165873f0cbe18c423389dd0eae1c5c34c86611282192c2228041051210347b589c111da224c0a683df1cca1d7c40e4041859602c4200863108ce27743ab871f0db61c5c34c87150d961c643a486930082042442e82cd1119042623983bc8083277416580b1080218c423384450f4627044768893029a03ac732812f077a1d7453f8f671fb20e3472d863713f2042c08480411a3e19f415f412f825e0ef2099c02913ba0fcc22288ed01d6002440e80b108021984299812505961cfc32a90b50b160ef453f84df008604ca1f9c009103a02c42008533059616a48a983ad843e0d2e1ed89e885ef267417b802913ba194c2aa810d0b6204944d188ed0162100416585d7088a1da4233875d1ecd0bde01489dd01e6207409f84a713d103ce026802914fe02c4200853300521d740268893010e27744a08653079227d4862832b07b21c344f4913513f100a605884010596169407990191b7a1e5c2988ca10f4e1a0c01440f38162100417b83c701e642d217bc0b10802190c73940b1816240e447640b185a643aa031ca4b1f721132005c009027e002a01ac84506960a643fa400b8abe157419385330a5e121c321842100c6133c8c68c9121361804058857f0aae002c74b80351a2a1ea41d68ef318ba068410d825f1b7e0fcc17b917f1669018e03182e10aba002472781a308a1018e10e852f090e108410d853300121ecc2ae83b90766068c0d4807900c6115c3028ceb1319102e5918829081602e2210c52f064e157c2ae800920ea257c02e84210a81121e2af8d191f22328427d445187721eca01ac4cf006a3f941d640b188a202c42bf844288b310746fd444989fa370c01243c383820d7481e405b805e016602c804d00b50b5e193802485ab080c3c584ac846703bc11942c988a63d0a0c3d1a1000103d659382b50d6a1b5c16a400f9b3a0b2407a800f05e60b5c0c383c30912121c224826b17de29fc39b81111a3e3c646078397199d11261e18487091241342248257030e03d43048165095511261e18487091241340c3800f05920b5c6ce80f50222095c3d543c385920bcc007901f030e0b246a782f3234e1da472c800f05ae367407a825705061cdc5f38bf3168e2fc41e184190eed061e164818704d2353a0c3c18b001e03d407d8187216a00047ae894e8593000422485330592339a224c13f10b2152a07ac2f301ea0c9c09f8095089238245e6444981ea0c9c09f8095089103d645d80f48893259470240f585e63fdc70240db8176436201ec0f51f15003e29182f30a4e00f404a80db0efe003c804844881b7116413480da88b3036c2d28523007a036c65d84fd1fea13dc29484cf012a0bcc0a081898a9a1daa0a0c5491ab1036e1798523007a025431881810316062406d80930eaa050427e8d511976355405d90d706ba0ecc3b543778c7e1df20a0c4651c22050206dc03d05e618c40c58d511fee025429385231af2339c31884670aea32ec16d84f71aaa133426785150222307448b403d807a0bcc2448762807b149c29182f308b2064c33d8959007a070406d853501760ddc32f8577203215d432185fb00ba107c85790e920e10dde6d581c1197613dc16d84cd0a2a233c1bb8b170aa500f617984590046435c22c852305e600f426784f909ee41cc711800e807b0bcc22c80230cf6149c291860902ca14e412b904d049e367401e8cbb15662d9439b84ab98ea317c63684ab16c500f6179802312b2064c2918577007a32f47d2876d01b7003c06d45778cbe134475d90730f7e336400785b70d0514e6293852305e614e455984d10b4a41cc3bf826a8a730bcc0c9802312b219ec2938523007a1f8c65e853504d61dfc29c88df09ed14e605d826b0bb6406484e85750bea1d3428a80e5135a2b2c51145358c4618742d2882c88b3148c179825f0a7211643b684fc88b309a417985230a4e097c12a80ff0a6a14e42438d9d0c1215d465d8ab305b621343ca873704423d0c22c45759956406229cc0ff04be148c00085390a970b2409f453989f213f42dc87a68a6b0bcc6a78ceb00023e740078ce68a4f14d42938e048a6b0bcc10e87731c09149e24482f312ca10bc76f8631064e149c09f45298c4618742ab889a8a4f2f347048e228a4714cc17988888a2b1a444c5450b8a66138e277907289ab0f6c41b44c98012370c02e802488bb019422e44c18cd237c2258c4091b360a32255c0210976345a08ec331023a23fa228ce830ba1000e0048002829f053c22844758ae203346f04473852e0bea236c04d0002030a063c04d0002031a1c6c1bb071a04b2235c04d0012028414b8a0488cb32ac80b41ff8a0a07fa22ec01f0cea392a0e0c04d0001056e0e0815a889313f427c84cd0cbe192430d85e6884b0734211c8591c71108608c83ac883f003402c43f7870a1f9c1604361834e0d821f9c4390a7210da1ebc13f064d0ec61ec890c871f002419d43378c2a3f0c62042a19872184c61d41c9985e2bec1d38c3281b713f4034894b071e32848c840bb8c821914315404d8392013433c807b82264592026c3d7009a00241d84053877e) (ReplayFast.packedGroup 6 0x90c174400d800207d418280a7058600344488fe70e6e37cc0bd41f583ea1d9c7a4881683eb07d4204898883eb00040b183411f860ba4602418b8002025c3839013071210240c1c2e50b0e058a0b9c25504be012c1348211043a08640c58155020a353c702817303ea22040e78481054230020b9c59517ea2f9c88f8bf10742277a0a6c2ff02e6095431f90048097097c12a82f7029a03fc081804b09fa0b6c27b8dcd1b42025c108821900ea205a025c21905ee308c0a680ff02063b3c108826901ee09bc6e98d97043a1db46c282c10096239c0c190b9066a46a20c1c6e30306085c11a404b9d9e09a419284f9099e2b2c159804a84df239c49d414d84d217a40a6417b952e2f946018c0703e21734674897a829b308c17b8211043209a4041917720be3614160892b1d9e0d5c07f8103029a0d9c8a0892d045a09bc54d817b12aa1cc451281f1172505ee17c911f059a05ea17cc983128e43944cf414d94522744515890113e213840a682cd0cb6119c17c426f88d22f545f28b8904de24e217bc21d0aca0bdc10880ff01ee0c8c26889751c1a3bbc716432385ee040c12f8e051846009217bc2f704be000408286331c0a009217bc00104d2086412f82550422087404b87071dde01bc809840905ee009470484271bce117c485834085ef3834716856483ef10bc19241f58fde316c62b861118b105460b88419028700840788d81064504ce05480c682170ab408541218386063c0c98d8b00e20544095410b8386050c3aa82ed1b7d04263c88a7e81e712ec2c940e190b2409a05bc15d1b2502c612083a2808311ac7dd4029809a10141ff8daf083e3b5200ac0b700820b3401480151126013408540298162100401480e10596454c07080b700820b3400a8893009a207405883ad080100a605b8041059a0054449804d103a00a44ee80b1080216a422280f3024204243428e470b5a18e438a89851cfe43a2090c941016e01041668015112601341ef881c81e703cc05b8041059a00a44ee899d0b62042605884010b5211142c580b700820b3401489dd0b9e137c85a40f3816e0104166802913ba26742d880b1080216a4222858b0eba173a070c0b1080202dc02082cd002a224c299804d027e250440e83dd13d101060208941002a223402683df1021011632b82991ebd0106070804509be0b2c0588401002a2234299804113ba02dc4e081b3071a40aa022c2cb01621004299901e80830ab4271852c802b00541448125016e02c420082cb00822674158810d0b4a197c01482cd0cba175c4eb8045139a0fc41f485311ef204fa022c015024a01041588029016e0b340224041877a005415189dd008203cc05b82cd0242005414480b1080204244088009010e25041e4844f13aa44d44ec4109808639bc0b88f6a81e702dc02082cd01c32734022c3d9128200241ed8810808304cc1e380b108020104043801502660a8c3ae894113ba0484144804513f244d41e489f4808b1c3419590c5140901060998941002a0a8c4ee83bd103a342c1e689f913ea171c091876f077a00541518133103a010c3ae8125000213f456d4015824a02c4200810913ba01042998941002a03cc09f881d13d201142728a7f09fa017455540158212277414d80b1080201042998941016e06bc1de875d097e162c00a82f6808304244ee8121016e02c420080410b1616a422286af01c22672090c6530cae04cc4a040e18212049453f83bd016e02c420085a9088a03ac4ee858b035e04841668657097e3c244a089d90cc231442e38d1f02461a5432485f7047e17e463f916701c10486084812514fe02dc05884010b521114075858b13ba06bc09989410eba194c78489f91a3e1a5412c8ab316cd010608489dd024a02c420082cb0c62119c0fa800912820ef453f875d05ee0054020869513f216bc7b34041821207d400482cb0162100405d875d024a29fc4a083bd05ee00544ee8653008207dc4c281210a7a27e42d787251fb107de3d88e8f05a9005608489dd016e0b3400a81f7069e075434a89d885ef04244ee8653016e06bc4ce82f708e61b843a48fc88083270416580b1080218c42f989fb090601020fac109024a02dc1de8a7f03ea0b3400a834300923a220fac1330217108440e4015821227744e6801507e6113440882cb0162100481584df0176270414d8657016e06bc1de810b08e61b8489e86ab03aa07d2226c2cb01621004815842187be25021f9c3f3102202c420083df216a25021f9c10913ba270414d80090eba2fca085c1090eba0ef44a089dd13820a6c32b80b7035e260417d86e10dba1b243a486bb03363f644ce90f913b1005608489dd13820a6c4e680b7035e02c4200851d0a66250400a89810a7a1d742ad4015827e02c400a8400821302c420081090a621ce2084c0b108020b2c3b640b7884202c4200810b121e02dc3ef8009059604244c780b1080214c4085890f1942197c2d280b70fbe013442e808711da0fcc46c913d1bba3d2a210c0b70fbe02c4200810b121e16940048941010e0b2c21083d911f5108632f83f10b460fa429885e31ada1662085c8ed016e1f7c0048941009a042c42e438d8b160ef414c85d2816f02c420082cb016e14cc44440b791da2504058840105960e3405b83dd11f604fc2ba843e83ef01240dc865b09d207dc23943f38372)) (q (ReplayFast.packedGroup 6 0x380411d8409157a061e229848c827b04dc3098343019600a41a086a9027a08445458163856a02e20afc0cb00520d04561841b1c020844545413d8052021412d824f04c23814108840902c504de014826115bd047606580290682098456f8ad3082a348c7008a6d04222a3200ec01d02da11d2065c24f17b502e636a8fa0816b03247d040658a0601946978e5721d9011e20d80b50c2211d44818b05154a0df402388d6816b007400c802114cd01fe25b84bb190d00c626384d30832335a014c25b04be00a4193803100fe000409e827880ff00a4042803104b608840af83270002014409b89af10b2093c130825f05e2085400b807f034e03947be86310dd2037c488407f846e05740f0403180520c9c42c825b049e097c0008137027a01448278dbf0242005c7be803c805302141a0825b049e098412f80b900fe02d40e087070a0e00040b2812520fa00a40c08cbd19da048401888c9018a302438984c280530704383800120fa070c283840d030e00a401e8d3d19b500a600081c10e0e070c0b280751f26114c25184a91ac200a408e80cb207a107c4d040cb80020d0c0288003002e32ec06584c3018a24c208ec5c91c22047411b402988a600a4781875906ee122a05ac0b900fe02148af407f84b6093c0008f4316d201fc1e28137027a076c05a8e81197d03c60b6801d019a15c415a867101e105ee6248caf194a08ec5e140b9810a0d0412d824f04c2097c0008125009a04dc09e817b068641f460e80b922be413c0b283eb124e0dac25b8713094102e60428c1d00020a2412f82610a0e05ec028813d009a04944d7803f0682096c12781fb042233140d681f5031220ec3f987df0172196c0d9832d03f107d61a1894d13fa27fc13b84e70a9a13dc4d54189983a06244b486ad044a1cac4944189983a06243c38bff02da2bea0c4c3431356062427b41ada0fa38fc00184930ea505ee00080591f6201343d940b990760de43f9405590b20152042c21d08da0f5c12f824f04b602e410e8213067611b404281f502f619a411a417b867614bc3bf813f04721ecc82d83f7035a05ec1a64239a07a08d431e855f058605ec55a81ad85662a5a042c33b0a5e11b409f89591fa238340fa802312b211b411c8085136a3a5c22840858326256423680848173096c127825f007e0d1c05c821d04260cec29789590326008c7118fd1027e06b42a789b503ea08e4042c2b120b202143d94239801603b20d6c03f1c4604fc4ac87b303ea0ee205cc34701720e3c09f40b9868e02e419d800b212d02e61a3833b0012096c109821d068e00fc28e824f05121dfc11c82a901721f7419b8833101e0e742f883e71036393c0d6864e84731b4c11c840a85530acc154836f069e0b44452896286f70fbc35c436f90b61f721b2c00907ad0d5e08686bc869f04fc445880e85f312cc30a841705f10d1e10e846d07ad0d0612f8b50866f00244144173896e164c6f2874a82bf1464702832704b6093c12f807f16d23d0c1e286f502e615440f78e9502be00ec2b58346866b1ac406485711e5109ce25b82730b250c8e018835b00b10c1635384bd09f10be62c98de50e890bde74b8e2d06c9066e35d86c703350ba61518590859b0bbc11041e9894a18d40f442c18aca214a150c07911fe0dea14ac0cd0ae23d6a11dc0cd0ae208ea149c62309250a460058fcc848706e4239414f88e2053a01ec113007905660ac824284df07041b7426d8382017211ccd03070908d62b482178016159a0fac545001204fc3d9405387a6014a0f5c3d3077e244a0f0c01517fd0386070813e8317013467341838f920f7c450417b8bba0f6c15941739d06136c74a40379aa63332019ceef006600dc7f1410783520a0c86440df8e8e0cdc15040d5823e09fa053c8ad08f607aa025cc0117ba0ad45db400d820e0864108825f04aa003406f80d50096029c0008be5152a05ec17441078432084412f8255001a037c06a804b014e000413482f7043a05cc083817b0b6a0b942c3829715262a1c15a89ca82f7086410e821105ee09a412f8255001a379c1bb90450ece0a04141833d1f1e45040d281a1035213641dd85e920be214a083c0df01aa09b45ea8c05180e15c425b81070812060c2c98de70e763d24064823917f9041e000914d020e42f43ce80cf156605ea0c1cc07180a12dc5ea8571175e10242c9873b0e7a0324397823921c22ff47a48427031505ce10c821104be095400680df01aa012c0538269043a18240b985bd067a404c2048bff0002060a0b9c6090432084412f8255001a037c06a804b014e000417b814d02e60b941f08587153d05ce17b825f04aa00340a6821900960004134821d02f505365598cbb1099037e68181e10ee10356049863307f9029e0a682fd094606848a3400d84aa097c025800104d20bdc108821d04320034171911122261b4c05380d501be0a74149888307be1f1206fc6190522202444a8dea81ab037c06a865112f5037e43883df0f85035614a87eb07be24da053cbe517ee2fd488f861313ca0f7c40c400d82e6095412f804b04d20bdc108821d043200346f38e090ece3d2406f80d5014e2f9206ac21d04d2086410882f70096097c12a8173001a1db439b40a7975a2fd45e98be717da1044700400d800200342ca8be5152a2fdc5d68bf517a63804204810701aa) (ReplayFast.packedGroup 6 0x1daa01ed0790002095c1338f330eaa09a400381531cc100ae83c8001000e095c496826708d245541348031095215e42bd859b0b42167c015803d1fe6057402883d1075500f60009155036202b2015c00104220b0c05681c31b7e00f43aa801700a200ac69e83ab1fc633b40ab840e8063252483c80011f9e001c05a892d018a00c4065826708d2032406680d31ee63bec69687650b363242069d0790002013418c40cd8002013418c903c819300040268bf317ce2bcc5a38bd3096a05b406680c91261032e83c8001009a04941858bf717ce2d1c5e98b3d01930d0c81e8c08806300044968fcf04d2417c2f48103006103160038409018a09a4270826920f200042f4905f1f9e099407f846900c2034c0a540c5819203142bd83d0818b41e42048001009a0314869813f198d0326185882a818b102483c8001009a40f483e90d3198e14cc64882010b7216aa05ac25520f2095c0008007009a02d481e905f0bd2302441883d5143d02d683c800100a2095c7e78007009a417c2f48251027e11a480f8221016a052c1038fc4816b070c662409f800e09aa04ec4a91352449a042c5451d2a245203fc0070d1501b6267835909f1018629980da80a713ac0224047909e212c2908836806302344b989bb21c62662014c05315ad009e2688846803b22d42a383a31f05006647f83b4800f032401480cb013e15c403081d3068212dc30980190aaa00c439d87410de6001c0138309035a346c1a1851f0609001e1a080cb00c2027c01480190aaa001c00e8341019603c404f40278682032c0308027013d00c60658061013e12dc30985710b261024702809f068210740658061004f00a400c85550062001e30984b70ae20ad42828fa1066a1afc39d86b30b1e07fc2e5800709ee12f43524019813e018406580190a0a0cd408e40198682032c023809f00c2184c2b8801900fe0d4c0d6401d84222ed200cc3410196011c04f84b700c2184c0148571003203340e983271c0a0d641a18409003a11d414a859304e605ac0b481270e76126c24f8503004e2c841088bc6804f19bc013832f0cda0274036407f8682032c04f80610063098412f8bc3042212dc0188b1880cb00240268870805302141a08047013e032c2b88061016a184c0148137003203cc032824f04c2097c65480c500fe05941088163178501fe3d5821100fe05ea062ce0104222f0a014c08500c2027c05a861300ca032c2b880290682031420e81ad1c0208445e440f38c2612dc20d817108e903160428c12816b02d4042ce0508120984032821100c202141278274816b027c02380cb068202d40628fa10d861bcc1a98458818b0194065809f0ae20184023808506820ad41088bcf06aa04dc16886a8816b02146564065810a01941a080cb008e018404f80f304c2031465680b502da033420e893102860d5458e40b58ae200640668b31163e10741aa82f912620c8409b816b0dd6183c34f80b480cb021413080f3018a032c04f857100c200a41a0825f0c2600c459581ad163100c6309816d003a03d403285ff00621eac65282c9178504de1aa81ac80cb0e4c032411d8e5a2862079c3410196027c06480f1896e381420480610c26007457d40c9810a30ca05cc3011b8a124204fc261186901fe204818680c3096c5ff40478682032c014808504b60984144811d064e03c40238ab900fe2ab404f81fb00c208445324061883a00841848571019a0e940b9874b1d72050c306860b0dd61bc40d7816701921ca47cd8fa11dba043415e85b10d9e1b4436686c9033a18ec13880610a02076204fc029023a0c9c12d8047155a03c41308ab90682008406585711bae1074184808500fe03340e982891512141405c8d1b1d72050c37586f10dde06bc35880c90d4e1ca43978f9b1f42164c76e810d05720adc30680f302f239f469581fd013e143c7da40f38b661a6c34b86c90e46131413840b981e2096c0238029023a0c9c1cb8aac808f00a4130825f0682032c08e80f1008e2b7c19385710c2602e420e80f30e821bcc1cb8d1a8173184c5458e01056a08ec204841b14f202e455e8ac308a60594246404781e20474193834101960334014808504b6093c130825f026e18c409e84b70c2605442ff815f1586064c02341518422297a09ecac915c60c3c25c8150826f00a41308adf01e2047419380cb00520d042b884b70c2604dc39d8593083a2b0209bc0f1023a0c9c0658029010a0d043848211026e299c69181b3157d04de3098571083a03cc0b9873d0e5e3b6c5348f430592112c86d8a6a81e3047419380cb005202141a0825b04c22b9c55b8ac701e22a4409b85ff0dce18543438d1315c21c243788d1b04220b7c7a182c90896436c56a40f184c202140148ae7068204741938ac7083a12ec065825b156e0ad40788fa114e61b0c064868d0de61cec37384591dba05942e5823b15a201d404b800909fa0d44572413782da0844539411d810a00a456e802904b62ac41a180cb005202141a0825b04c2097c08e81370ae212dc30981ad027a0624533816d003a03d420d8a8b158606ce16482df00ca2af20c4c613096e38147be84090c62297c0c9801d12220e6c537413d86820d0c09b80cb0ae2184c0d6811d005204f40b28171042206247028f7d08123804547418983122b0a0d6c021083a0dea0c4c2111516)))) (q (q (ReplayFast.packedGroup 6 0x48c476804910b2054c0558d46809303cc2e588cb0f0e013442e804911f5048e086879f092e04c43ef410d81e606bc0d9818901e501e603c808f91f60f6c1d880090fbd012627e804902e101e607981230fbe0434476807910ba0a6c85083df0dc20f2c4868749120a058446e808f09be04ba0b0c3311a1a06a43ba412f82461f7c08688ed01e601e442e83cb120a0cc485086e10d2605cc756410d825e048c3ef80f31196064442e804302120cc48518d0d11b206a4086877511b9043614e85b11d5a04340eb81968293064442e412f921a04bc091c0090246190489a81528247232c00481532146236489a86450a6e02ac710833101e6013442e81bb121a194c42c85cb0f0e0a74091875708ce109447681b1097e162c2ad851d0c51048e055804d10ba002448680f30e2a1c7c0cd86db11ba42840918eaf11da07340a481ab0f2605841e040f3831a1f7c0798131809a2172079c8cb030e098409881870512070c4768153121a0f6447d8f6b031a1f7c487819d121216ec856808701e60e020cec131030e0a240e188ed121a125c370870f0d263dac233890f063a039c0ce843507c610f415188dc833b04c40e188ed02a606343ef890d033a241a0c6c131031903ce233890b01e60fb42208600830f061c0e1d111121d067632c8243052e1b847b5843b07020cac04390c4830f23b40c3885d11960a5c5f74187830e04c600487df033a070c48280090262243a0e1c00907961f7a0d9d15511d906c60dc829b20ca1b9438d83d907921254485844f11f624141c0890906620fb468441af90ba0a74465419d87b623ea03cc07911d9064602687df1f9e06361ef890c80f3232c03c82890532243c3dc818680f301343ef81bd02320f2c48290cd0eb20cc432e890f0b5a191c8d282fb0dc21d241ef818d135a0ecc48685d500f20fec62e84df1da5063602687df02320f2c70f890483130a644654187857e24320c2c10308a905de0cf817681970bb4065417b800e28cc01782d5046105e60e58117054905ce01f836882e3000454f416d9bfe00aa0b5c1dd019d05a6003802482cf3e0c0c841658caa175206bc0d7013d058e300846107f233320afc00b1111054e0f5883e8203167c626407f80fe040461c407f872e0e6c608405780ae001c007405785e6070c07f8dbf00fd00b6016805682a308a4806414b8a5e0a420a1cc4d1359007e00f84b91e7104f61448a7f039e16f48554137809a002444c804d00120a5c1458882826304fc37e41279da216dc4f541158b4a380c3d490870b7213e2029c1bd00a502a600480a9132e0f4c4c840a981521ec4108846c8153045409380a9009a000405f82f5001204c445c829714b504c61c0804d20da049c08a82971ed5049e4b3800907a625c208ac115024e443c0048a0b07a627da08ac11513c6073400489970792265405580c6822b172c0048987141604544f684e513da01343e680090222254427e804918e22b6c20682b0822b172c0268131141204444a8804d0f9a0024505865309ce1c341958e9500120452098c00921460452093ca0d13c6266208ecb810b9a2d52084c7df0796241207aceb110b236c2079ce8d07da116a06fc0ff0d1502460c6846f08f211fc52b406d83723972027c0ff036101060048040809703cc0e08095012208640038ec1009a03d402585bd0f7a1ebc19e82550d8a16d45ff404b81ea03cc0e080950422087410c80071d8201340e78595009e01b406f826904ae169c7028881090230a454e8b53186e012c223812903e22192036c00716c1013e02680071d82086410e80f301ea165402781cf01be09a42d38e051102120448d8c10809f01340038ec1039e0704027806d064e327a036c1c101e603d402680071d82073c02780950012124c2d390ef00da382436290c5014101b60038ec1009a07040e78363009f0024036804e81eb03cc10e8219000e1db2079c0071d8203c602680090211013e02780c281c714ec00487b281b7167c25740d38b4e43ba066c00b1a6d032612b8106816b001c8894061800e4342018c545046900ae003802b20f200040268031083e1e0405a4031805641e400080311f7208ca01ec5650ed500c603090790002013409f826708d226bc12b802b00a200c4077803d045a0844064406180563a0c83c8001009a04fc82f82c0806304d409c80f7235201dc3f2402b80c200ac01882dd20f20c8c0038001009a02d4028815d1cf23fcc25781850262095c80a81f28063001c018826720be001c0309079000200c413385e9019901860308564806301842b2806100623bfc83c802b064600041cc804d0ed501861a3802a806300ac1108ef120f200ac2b28007000201340068469135e0c8c01881d10e0e038c2d4859f0d6e1422018d07900020134006800708d226bc2f4905f03a2052c0308e908057001c83c8001005600c42f4905f019b013474840cb81fe0742062c2211dfe2c5a01ec04d038607440068135167201dc110402ba0f20004003803104d2099c8aa803d005611a483c8001009a0744071402b807a00ac83c8001000e095c133846922aa09a4018804d0b4a02d409f81d101923c7c3b580c50491032683c8001125a2fbc46d893f03da30c2062c7d70e0e0b3205ad079015b062c000403d807a41e401580310002013432186450c0612bc26e903d0666) (q (ReplayFast.packedGroup 6 0x399c1a38fab211203740da83710542160a061c0a707da110407e407f801201fc3e54089811200243e583db113e03cc06140fd814e052c75040f3912621ac00487cb11624434370874914fe137c278800b01fa422c7b580f30b16119c7c240fd91621984079c89302ca3dac2d784671d42029c455815702c5030e1e588a6811300243e584f500ff0f6c44f40499256343201bc0d3068e159401b804919ce1dac748905f0e0a44c40a2835b0dc63a541dc908d005501260008037068e1594069807f03e61c14215804880ff00dc1a38565001a1b140b74037868e1594026812f018639c41938e0506d203cc82f87050856099c362807f17fe434405088af008a084400a8333006e02246c986a281e704bc061804d068e034c45886c50e0a382407980fc8093099c02440fd94fe379c8498a4c81e7003413290d081a73814193901d09ea0d6476f85a71c8a034c007846d02de1dac36280fd135901263748193009103360038bee818b0334012409d97ea2a545f38beb0a061bea048c4a303be213202ecdff0459013e0e0805d055a002c02781c100ba3a6420f8edf02ee03141e1826705da26a404e81150ef6083c3d490ef0a362464079849308c2024461740c5809e070402e81770016107c02d89a9013a39e4153824b04d6144c110404f8382017476f866504de002c02787a91d4603fc13282af04aa0584110820517fe031400a416184120b0a027c0590382017409c8d3d001609bc27786650bb226a42548513119a089c381817d009d00b609a802c824707bc02a812313490526175814882b333d42f78e9682a716f416e9049047a1dc480d8e3b004e292a0a8c33f06fd052e3008f8c8293087c6be41438002014409c813500ee46a20a0c943038d04c66ef9130825f2164193405580aa0162093c40920ba36bc14641238e4203e208fcddf218d046e10e846c822310dc6b4809e821b077416a40ed85d2047c3ce89cf1421039e55980cd807638b2064cbfb17f20e2c6024089870630da03fce71038a08640c740478aa60f54023404b879e1fc200ec01d0cca012c005859b14ed012e00e8665000e43bc10b401d83160c9c27c84cf201201a4003801d08da431402582111ab20d1200ec4f9099e0c9c0348ca1000e007400084f9099e2b2c3628182803b0004565800701ce003413282550f0a0a0443e8d8f0f9220bc40d835710090066492830300fd003e003800f00962fba007c32706be003c7028103000e0512007ce05001e1dac10c8bff186a0c9c278800b001e30cc00c84ff0a06356460f40198c26002c2aa840904e615b425788b5000e371c5f7801d0621003e00780c9064e0d6417687071e3e0062007c0c9064e0d641af8211000e0034066809f028a100c194870700ea1eec00780ed0a220dc44d681ef1e8a1e7408684f50d8a2fbc193835f0b2a022447b86e2811302243f682cf01a104360a28cbb01df00745f740ed9aaa12147f68c4d028103360ac8245028503261938359218a132c00484f70c82191c00385e680772fbc2a3803b01da08cc077817b1b2100ee07680cd0cd20324004892b16e23834101810d028a112407b803b06c504368798e95006903b62a3810d1f1e0334334863f019203b45f7410d8002033433480c900120a1a076c7371d1e2df2064c00701da13bc08685bd13d6228c70680c90ec1043607684ef0a8e08bc45187a9040a42a2076c54701d9042643a8ec310e103ce48c8d9a80ff1fe4412828b101100ce1938c088047168445a401d851200740118efb00460a240a5402380020a24011802506ca03cc14480230002009400e8ed3050a06940d082ed0a7e3a7c702402380460004144831300663a5c00e8009027e2aec3c74033803a1592011c28901e6015c17681dd0a8e0b542148cbd0462046c07d823f01ae3fe200ec0570512000401180250212007407982ed0066151c0ee8429197a0b5408d823f01ae3fec11840338012008c144801d0626132409f82ed01e6000401284d103ce02c40868221006601fc53f410d80020a2401284d10012132409f8db704222c5c09e4107a32621d414d8956803b049c000828900460094268810d003a048c0ee810704060542083c665216e16f426882310222041a091c5bd0246009a00ec10d051200040118025116a090400e412789ea00041448023004a068408690f7024622d42be81268247199426890b7022309ec6e3410d8cca042414480010046009426881e51f06215410282ed0b0212ba084c10d05120c4c0008023004a03cc082811109a203ec4ba8429021202c42e3827d02fe09a4258410d80020a24011802509a2199469f810501f625d408681e51f0615cc295885511021e844518205095e15fc146410d80020a2401180250b7a042607d842904aa009a011c861001243cc7e88023010a00d2011c28901e60bb40058ecd05020a1429f8255004503ce14482e30e6d023e08783e480f31874311864880a715140048052808b03cc03c8909021a232c02480090fbe011442e8043036e38ac34986e11e4623b404781090a8a014e09f86f8808b012407988cb00f224242d780090fbe0644476805311f606fc02284df0631012607985cb11961e1c486810d00f224242d790fb0e9e1b6c09188ed00921f7c68581488093243408680f300f224242d785cb11961e1c87d874f0db6) (ReplayFast.packedGroup 6 0x2fbc0e080f10082002402780ed107a0edc1d78e971a9a3e3c0b54009809a00240e7404f81623f6c0d081328013013400483d3026e3ef2016cb1b08c50076136804f005a016c00e402d800e0704027805b0dfe00b47678bef01860f6c00c404f80b600ac0e080e8805b00b402d850704ce00742f4402d800e016c128892d04ce00b40e0802320fa012c1e184fd11923a6420f8219135e083c10d85551e5e1fdc027808d12322c2a027cbe7175a3fbc4338bf480972fbc83e8ce4805b0994056813b00b60704016825504fe3a64081832501ee09a402c8ecf01fe0034005804b0f02088402788c9224e08345f78301011a123c093405980b60704134903d00b21264005815f06ee150a025c05b0056094c82f810a804f2acc0258026818f10ac00740bf84ae003a04ec307013902ae06580ee81533b7c019400b801600ca041cb1117ee2fac5f38bf515e612dc22e40678d8a000a009c013029900f6141914700ce3964790402380023b7c00380231c0a0134193835b01c2014405381e9010600f2053c5e90151008e70289af038216a476f842f0b4e029c01183230b42001c03988cf0ed5008e1a380230ac1029e76f80330cd5016609d80a700b2029c09d81150bd1016602c802f09fa02a6015905f00fd029e02c802f009a40f409d81f704b203542d28d9509fa3e9a051c01f0289025621980dc810f161400a406d86c2233a025c5bd1b2d00fe14b80cc8073038401c4029817e000c00080290096259c01f89f7052e35143708693152a000c151806d136d00fe025910f0cce02ac2a940298096259c05f8003008620dc014910f13ed00a6025809512ce02fc0018043106e002408d803f052e021c01584f30052400c7388d33008a3f2c7b58a3f08ce16947cf408792ce02fc0018043106e002451d80a70dba1aec14b80a9044600fc0ea8e97014628b486290031ce234cc0228fcb010e28fa05fc04b017e199405540bf809a154a04aca1b012a002426a409594360f6451d404b80960254055c0090062054204aca3d12ce28ec3bb86530aa600a404a804d015607048018e710006031c699829d039a021c18a404b80961ddc320864b147a259c04aca3b0aa600a41ec804d218a286c001832b06620a743868a368097259c0048837009600044ae800280970024330866913ee20dc0de812f12ce28f488686e50e360f6c50d864b092a0c5423380fc8067001c2b280e10066012c02d802a8097002402540338aca038419380330aca14bc0708025017e025449583b901c502fe01288b50c6a3e0a019d143000e3d3c05f80070aca03840198688817f001c000856501c20b5c2b280e11d2e33d42a78e251aca080c256912d07f2110a04cc11301c9025674b8cf501323892047c19f011501ee003807a810704c44674073834e068c8988e74803f070476f876b19ce2b341d4835d1d2a0b641ae8edf03822e3c6078c191ed219bc09f86eb186635cc00f802115f600345a840658126033a030c6e300ca254c170806500c2254a032c07311a601944be82d3062d0196041807300ca25c4026808f028e36e2047c2f5059629c42fd8195063e25a4082907681070bd4026846720ee049418f4073809a25a41df896f0156000405f406585ea0194026865d00e60a247de834911a62dec43189450e321c547ea870f0e22023c4bb4073828e01940dc8d5d08da020c04a88d301d601ca047c065021e197417a804d16f6023c2eb894512f236b47de412585ea019402682891f7a16f43d3897d028e0bd40928bef1b723ef416781531289051e0828968825f259c14c8a3c825b3a5c04240639b22018a086c09b1db103a613180e90add042e2f4807e820b042c02b847b0219030608280c0821b04341ea87fa82433e0403f410d8692042e0a3846708fa234435085f9021a1a74085410d8a66042e1e988d2811f053c31b808e81fb03fc06040f38e6e0ac45f740dd92b63d0a061c8c91b8624bc44e878e81830bb409040b581fe042a027c4f5009d029e32d82428143001c086409b822e0e42025c8ef0096248a03fc07f0ff20f544b5407f801225ec1e9896a80e71c6438b86930d3204b40cc8174800701cc0018ea100fe224c459804505a636e2001c0030142000c0b781c50156025400188af07b2030442c889e80ff01fc0e68003115e0f640508423113d01fe001816e80e701cc2c58003115e21ac04488b1016a224c0ad84be80e701cc05a808914fe224c6f384671ed501ce03f80b500e6022600382ef0eda169432f85311d4601fe1a3877e807316941778465087d000e00182e100fe22a401c85a9000619a400487cb07b6227c09f8c832056158a01cc09b1162000c334800901120a2414f886b10fe16c41738ea10072137c0b3802a81374454001407f800601fc88a88b080ff000c33480090f96195403f808905120a7c435887f0b620f6c44f813f014e1c6438a87490d76175426f84c110e621dc04d88a6814f19540df8863092a011423381488113445c001407f80121f2c0df80031166452c144829f0b1a21fa001c003027a01fa001c08900121f2c1e588a70a8a453c4498d4500121f2c32e83cb114e3dac370874900fe22cc23b88a90006162c09f86fd1162030c75588aa8007022403f88931ed6119c00487cb0796229c75080a7116611dc45480dd00062fba06ec1571aa6))) (q (q (ReplayFast.packedGroup 6 0x44c402e404b804600cc0254065821a03d2030c0e100890176118805d0c8e372a02fc00f01c2088202dc921008d0116007912e80870f7c046401f9c8a00cc022401b8b3e007c229826904ae006c080837100f2036c26b806c8017002c02140278016009a009c00b0025015e005806080ab002c076404f80160532026c00b01a1011e00580e88083002c6fa403b801602c201bc00b156500d6005866a805b002c47a40258016013a010c00b1325007e02b906e802f019c008c011068e30ca008c011003e10ac00b401f80220e7c0638afa8023003c0088afa802f001c006c02318620d1c61985590bd2417c00b800d1c09005e00581450d8a22fa006c00d085a0d1c0e48007006d00461d38c2e8013002c004400f8016004410c821d002e16a405d821100ae1da406780b7012e030c00f8483004a001c00784a505b6079c053400f801a027c125800f1d2e0b1c00d400f800e00346238407086e003c053401f8022005c108893b0b3a4112001c00b00060f541e980ac8037002c07540118016007c10e8c330022005c00680690036008c00380bf004200b45518bf7187e04a40f88145021100b630986c5028a417c2f488c0804329d45b18b55023a07c4090401b802201a410e8c33002e1024108800d00422e045a58613072e2cfc2828b4b005a01ec00d8343003a29d2010c01100d2087461980170812084410c803500762eec60b850500420e5c433802d0016008420483970e3a1bac37b8bbb0a0a0104612806b06da0ea4075404180ea115c06e8e9b008e0b3c00382e3008100b625c802c8077303c10e8c3300d2184c01d8397014900ee005849d035a0d0c0044035801a10e2016cd270e39007e0088219001a027a008c011002e095c13084090422086410e800d012e033c06e805f00de01c4799801f135e0bf417f81a10c7e18f4141802d1bfe242c2488c2116a62f745f88a9d17220c34292401f8016169c01a83951fd2007c5ff816d05c900d661980010d8a16d4001805517c9004600b85a704ae09841088219043a003404982e302aa30cc01a803b009a0044362800300aa2f945f8911f0c2e223a02ac00b063e148408388c0809b0074060800080773f8c06f87bd01e500d600581a7034644a403988c30011005e0058211043208740068c33002e182402b803516da2ebc28280dd1c0a00245fc80c906861d6a01ac01700ae037410e8219042200d400b8007222601dc02b8e05183a005200bc0350422086400b803b00d201342478f53010e001c888808f05f901360058017006a00ec215821d183a095c10882190302002424580eb011602d41d480b32162001c03281cf03c500ee01d800d00a9005e01a825700760874619821104320034194891f0916005c2298387009a021404082b500b501360268bb080b7002c02d83d513b502160428bd68103303c0268081056a02165ec8413168902061cb8046809b2ecc2098b3e808f0f7c026403b807608740238c32807700ec02b80dc80f72d2c59f84b906363494870403b9c0a087401d407784ae3712034c21917fd0156702891e808f002c023403580160874619805500ae00d40234055843a00d470280dd0077307401440359c0a003483e4033803e002e0198007006a00ec0968007006a002c00e82d6806b001c019914b01c613d401a8bee80a7035402a404993660f5400c4045855a3e02020c04106960104632800b01a100962d2865f0092142c01280448093001c885404580d2001c7514043800e028a018c143003900960708574802f055405c401181fe0ce2005c0170022009400581191c6a387a005c0310066009400580170a8a07bc17b80850ae61c9c0f484ac806300940058168804b005c019835d1a1a15144d681a300f5002e05480170022002c37e8e350092343200bc00700161bf40298bef14fe0f5405e4011808a00c4330801109260e0400b80250cd2002c2a281ef165233541cf800300aa231c09e8ad900860202008c0110a8a07bc8734011806219a402280110cc218f405790c71e6e0dcc043890b09223252022c0070155005e2a281ef2172005c07d8096804b1514012800b0dfa01144248049a1e600ca022ce05004b00c433080ff0a8a07bc02280252172025a022c0ff092601242484025801600c43308669002203fc31e854503de23c40228077004a3004043825902ba0b12012c54503de00c433080ff001623c402280770cd2004431f8759004a300203bc0ff07021a8c024c0f906e6047a012c0ff010e040c6cc80291eb20a32008c0e70a8a07bc8d480af218e15140f7803101ce01dc8d4801109da26b474b825d0e420094024803280ef002c2a281ef0062198407380ff04ba159402480c5026a048c09c835d00ee468c06c84930129039e12e854503de002c02a80ef006219a431f86fd0aca43cc0738d0d0352093407940ef801615140f7802505ee00ec2b2404980161bf476f90f3009100260048ce6810f00240434073801201ca076c0090cfd011e0048046806b002401a408180120202006c0090019034600480d08033002400c40bd801202f2075c0090ed503a600486e281cb002410a40dd80121c1a067c0091ddd030e0048f1e8163002474840978012025a056c0090f9d023600487d480b7002440a405980121ff2027c0090ffd0136004881080832074004c0071d82) (ReplayFast.packedGroup 4 0x4c17881cf17ca020c169809c801703840228255000a009c050828e800b001c76f8011000a0514033400584ca0014003801a800b001c19380e106b23b7c00580371c0a3fa400b840901c209a42168427012a0044002401b8022034a00cc29d01990006000801c8017003c1104001803e09845f7800f003e098401180e10002172c005826704d200640278d1f0056032c0bb8179013624b408b8dcb227e077c0508943005204ac04c801b007a39641fa802f053201f43748cd309ce00b2017c0570dd2010a00dc01b123900ae07a8052803300044d785cb00320f7c020400b84ae007a000c01f04ae26bc00f826704d2003c130802301c2000406581770016026c6e98117125a18d402784ad228e347c0488dcb028200a4095802b00363962015c0d70dd20152014c3752015002e0058049003e09a4130800102ee099c01189351bde014406585a70112018c4b0801f00460a4c48f400b803e099c00780e10016166c023802b0a2e0882005c01f000209a403f800b0055007e017802320fa007c00780e1055600a200ac751002a1434014402f8062018200fc02f006200bc107809f0002008c2188437087200bc107805102562214072820b040605e408b90f9220a061400f8111219e120c01a402f80be09440708045000e012c07a802f00ca)) (q (ReplayFast.packedGroup 2 0x3c01d4003809a011c01f8002801f000c00c80468017002c00783d50041003e1ef800b804a0f4c02c4005806613cc00980111b0a22dc13280e1008a455401c8fe91ffa09a412a800f000a002c37a82470029004e007814500ce038400282ba8023003c070834304aa09a4888804504ca002c02680050dea) (ReplayFast.packedGroup 1 0x12000401980070002001401b805b17dd000600180cd051200040a2826901c2011407b800d014e0d9c8a281590456002a001c0032222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24496 : (runProg 6 (evenMask 217) (s24496,get4 s24496 0) p24496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h48 h82 h86 h88 h90 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1051 86),(R Z5724 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,(R (R Z7518 u24 24) u88 88),Z2131,Z2131⟩,(R u127 Z3164 127)⟩,⟨⟨Z244,Z4984,Z244,Z244⟩,⟨(R Z1389 u95 95),Z6767,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2365,(R (R Z7692 u44 44) u108 108),Z2365,Z2365⟩,Z3376⟩,⟨⟨Z498,Z5155,Z498,Z498⟩,⟨(R Z1655 u95 95),(R (R Z6957 u24 24) u88 88),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u49 Z2701 49),Z3663⟩,⟨⟨Z706,(R Z5445 u102 102),Z706,Z706⟩,⟨(R u40 Z1925 40),(R (R Z7166 u44 44) u108 108),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u113 Z2953 113),(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5760 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2168,(R (R Z7542 u24 24) u88 88),Z2168,Z2168⟩,Z3214⟩,⟨⟨(R u15 Z318 15),Z5018,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1423 90),(R (R Z6804 u24 24) u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2524 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1736,(R (R Z7004 u44 44) u108 108),Z1736,Z1736⟩,Z2767,Z3765⟩,⟨⟨(R u79 Z743 79),Z5598,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1941,Z7387,Z1941,Z1941⟩,(R u90 Z3001 90),Z4516⟩⟩,⟨⟨⟨Z155,Z4876,Z155,Z155⟩,⟨(R u90 Z1265 90),(R Z5805 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7566 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z401 u104 104),Z5056,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1494 u95 95),(R (R Z6843 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2598 49),(R (R Z7790 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3559⟩,⟨⟨(R Z613 u108 108),(R (R Z5249 u84 84) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1817,Z7072,Z1817,Z1817⟩,(R u127 Z2834 127),Z3848⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5654 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z2033 40),(R (R Z7439 u44 44) u108 108),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3057 127),Z4733⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4920,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6715,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2344 u111 111),Z7648,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z450 65),Z5128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6879,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,Z2660,Z3616⟩,⟨⟨(R u79 Z660 79),(R Z5275 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7108,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2906 u104 104),Z3883⟩,⟨⟨Z963,Z5692,Z963,Z963⟩,⟨(R u40 Z2053 40),(R (R Z7499 u24 24) u88 88),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3115,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4836,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1058 86),Z5732,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,(R (R Z7522 u24 24) u88 88),Z2136,Z2136⟩,Z3177⟩,⟨⟨(R Z270 u22 22),Z4991,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,Z6782,Z1394,Z1394⟩,⟨Z2393,Z7696,Z2393,Z2393⟩,Z3415⟩,⟨⟨(R u15 Z513 15),(R Z5159 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2727 113),Z3697⟩,⟨⟨Z712,Z5462,Z712,Z712⟩,⟨Z1929,(R (R Z7309 u24 24) u88 88),Z1929,Z1929⟩,Z2961,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4859 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5772,Z1167,Z1167⟩,⟨Z2172,(R (R Z7553 u24 24) u88 88),Z2172,Z2172⟩,Z3224⟩,⟨⟨(R u79 Z334 79),(R Z5022 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1432 90),(R (R Z6824 u44 44) u108 108),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2534 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨Z579,(R (R Z5213 u84 84) u102 102),Z579,Z579⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z7027 u44 44) u108 108),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,(R Z2778 u22 22),Z3774⟩,⟨⟨(R u79 Z751 79),Z5606,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z7395,Z1977,Z1977⟩,(R u90 Z3010 90),Z4544⟩⟩,⟨⟨⟨Z161,Z4884,Z161,Z161⟩,⟨Z1277,(R Z5814 u102 102),Z1277,Z1277⟩,⟨(R Z2241 u111 111),(R (R Z7592 u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5063 u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1499 u95 95),Z6847,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2610 49),(R (R Z7811 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨(R Z617 u108 108),(R Z5257 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1822,(R (R Z7084 u24 24) u88 88),Z1822,Z1822⟩,(R u127 Z2846 127),Z3860⟩,⟨⟨(R u79 Z789 79),Z5661,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z7480 u44 44) u108 108),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3068,Z4741⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4927 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6723,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u48 Z2349 48),(R (R Z7662 u44 44) u108 108),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3299 127)⟩,⟨⟨Z460,Z5136,Z460,Z460⟩,⟨(R u86 Z1541 86),(R (R Z6887 u24 24) u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2666,Z3620⟩,⟨⟨Z677,(R (R Z5282 u84 84) u102 102),Z677,Z677⟩,⟨(R (R Z1869 u104 104) u108 108),Z7117,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z2910 u88 88) u104 104),(R Z4016 u102 102)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5708 u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2107,(R (R Z7503 u24 24) u88 88),Z2107,Z2107⟩,(R Z3121 u108 108),Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4840 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5746,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2144,(R (R Z7527 u24 24) u88 88),Z2144,Z2144⟩,Z3194⟩,⟨⟨(R u86 Z276 86),Z5002,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1402,Z6791,Z1402,Z1402⟩,⟨(R (R Z2398 u102 102) u112 112),Z7710,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3432⟩,⟨⟨(R u15 Z531 15),(R Z5164 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2738 113),Z3733⟩,⟨⟨Z721,(R Z5474 u102 102),Z721,Z721⟩,⟨Z1933,(R (R Z7316 u24 24) u88 88),Z1933,Z1933⟩,(R Z2989 u26 26),Z4320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5793 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2183 u108 108),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3228⟩,⟨⟨(R u79 Z343 79),(R Z5027 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1445 u84 84),(R (R Z6834 u44 44) u108 108),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2542 49),Z7764,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨(R Z590 u44 44),(R (R Z5238 u84 84) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1796,Z7034,Z1796,Z1796⟩,(R u86 Z2788 86),Z3814⟩,⟨⟨(R u15 Z760 15),Z5614,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R (R Z7401 u24 24) u88 88),Z2016,Z2016⟩,(R u63 Z3025 63),Z4564⟩⟩,⟨⟨⟨Z176,Z4897,Z176,Z176⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5822,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2318 u47 47),(R (R Z7626 u44 44) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z426 1),(R Z5068 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,Z6861,Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R (R Z7836 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R Z5261 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z1830 40),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u127 Z2852 127),Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5670,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2042 40),Z7488,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z3094 u44 44),Z4749⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4934 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1366 u31 31),Z6728,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2355,(R (R Z7679 u44 44) u108 108),Z2355,Z2355⟩,Z3320⟩,⟨⟨(R Z484 u26 26),Z5141,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1545 90),(R (R Z6932 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2679,Z3637⟩,⟨⟨Z690,(R Z5295 u84 84),Z690,Z690⟩,⟨Z1911,Z7127,Z1911,Z1911⟩,(R u49 Z2921 49),Z4084⟩,⟨⟨Z990,Z5715,Z990,Z990⟩,⟨Z2113,(R (R Z7508 u24 24) u88 88),Z2113,Z2113⟩,(R u63 Z3128 63),(R Z4774 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5753 u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2154,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2154,Z2154⟩,Z3201⟩,⟨⟨Z300,Z5009,Z300,Z300⟩,⟨Z1412,(R (R Z6796 u24 24) u88 88),Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R (R Z7725 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u79 Z545 79),Z5175,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1723,(R (R Z6996 u44 44) u108 108),Z1723,Z1723⟩,(R u113 Z2745 113),Z3760⟩,⟨⟨(R u15 Z731 15),Z5492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1937 40),Z7343,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2994,Z4464⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4871 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),(R Z5797 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2188 u108 108),(R (R Z7562 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u40 Z366 40),Z5039,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1465,Z6838,Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R (R Z7771 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3525⟩,⟨⟨Z602,(R Z5245 u84 84),Z602,Z602⟩,⟨Z1812,(R (R Z7063 u44 44) u108 108),Z1812,Z1812⟩,(R u63 Z2808 63),Z3832⟩,⟨⟨(R u15 Z764 15),(R Z5623 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7408 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3049 127),(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4910,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u90 Z1324 90),Z5850,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,Z7641,Z2330,Z2330⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u65 Z441 65),(R Z5093 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1528 86),(R (R Z6874 u44 44) u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2635 113),(R (R Z7846 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3604⟩,⟨⟨(R u79 Z656 79),(R (R Z5268 u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1847,(R (R Z7094 u24 24) u88 88),Z1847,Z1847⟩,(R u40 Z2871 40),Z3879⟩,⟨⟨Z937,(R Z5674 u102 102),Z937,Z937⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z7495 u24 24) u88 88),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z3099,Z4756⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z6738,Z1376,Z1376⟩,⟨(R u48 Z2361 48),Z7684,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3357⟩,⟨⟨Z489,Z5147,Z489,Z489⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z6951 u24 24) u88 88),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R (R Z2696 u84 84) u114 114),Z3644⟩,⟨⟨Z695,(R Z5304 u84 84),Z695,Z695⟩,⟨(R Z1919 u102 102),Z7143,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2943 113),Z4152⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5719 u102 102),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2121,(R (R Z7512 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3153 127),(R Z4782 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1052 86),Z5725,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,(R (R Z7519 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3165 127)⟩,⟨⟨Z247,Z4988,Z247,Z247⟩,⟨(R Z1390 u95 95),(R (R Z6774 u44 44) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2380,Z7693,Z2380,Z2380⟩,Z3378⟩,⟨⟨(R u90 Z501 90),Z5156,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z6958 u24 24) u88 88),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,(R u49 Z2706 49),Z3665⟩,⟨⟨Z708,Z5452,Z708,Z708⟩,⟨(R u40 Z1926 40),Z7172,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u113 Z2955 113),(R Z4212 u84 84)⟩⟩,⟨⟨⟨Z88,Z4856,Z88,Z88⟩,⟨Z1129,Z5761,Z1129,Z1129⟩,⟨Z2169,(R (R Z7544 u24 24) u88 88),Z2169,Z2169⟩,Z3215⟩,⟨⟨(R u15 Z320 15),Z5019,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1424 90),(R (R Z6805 u24 24) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),Z7740,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R u79 Z557 79),Z5190,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1737,(R (R Z7011 u44 44) u108 108),Z1737,Z1737⟩,(R Z2775 u22 22),Z3769⟩,⟨⟨(R u79 Z744 79),(R Z5599 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,(R (R Z7388 u44 44) u108 108),Z1942,Z1942⟩,Z3003,(R Z4519 u102 102)⟩⟩,⟨⟨⟨Z158,Z4880,Z158,Z158⟩,⟨(R u90 Z1267 90),(R Z5806 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7578,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5060 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1495 u95 95),Z6844,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2606 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3560⟩,⟨⟨(R Z614 u108 108),(R Z5250 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1818,Z7080,Z1818,Z1818⟩,(R u127 Z2837 127),Z3849⟩,⟨⟨(R u79 Z785 79),Z5655,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z2034 40),(R (R Z7448 u44 44) u108 108),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3061 127),(R Z4734 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4924 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1330 90),Z6719,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2345 u111 111),Z7650,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R Z5129 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1538 90),Z6880,(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2662,Z3617⟩,⟨⟨Z669,(R Z5276 u84 84),Z669,Z669⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7113 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z2907 u88 88),Z3885⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5699,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,(R (R Z7500 u24 24) u88 88),Z2083,Z2083⟩,(R Z3118 u108 108),Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),Z5735,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2141,(R (R Z7523 u24 24) u88 88),Z2141,Z2141⟩,Z3182⟩,⟨⟨(R Z271 u22 22),Z4992,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1399,Z6783,Z1399,Z1399⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7700 u44 44) u108 108),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3417⟩,⟨⟨(R u15 Z517 15),(R Z5160 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6977 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨Z715,(R Z5464 u102 102),Z715,Z715⟩,⟨Z1930,(R (R Z7310 u24 24) u88 88),Z1930,Z1930⟩,Z2965,(R Z4228 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z5786,Z1168,Z1168⟩,⟨Z2179,(R (R Z7554 u24 24) u88 88),Z2179,Z2179⟩,Z3225⟩,⟨⟨(R u79 Z335 79),(R Z5023 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1433 90),Z6826,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2535 113),(R (R Z7760 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3510⟩,⟨⟨(R Z587 u44 44),(R Z5235 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1765,(R (R Z7028 u44 44) u108 108),Z1765,Z1765⟩,(R Z2779 u22 22),Z3794⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5607,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u40 Z1978 40),(R (R Z7398 u24 24) u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3012 u114 114),Z4548⟩⟩,⟨⟨⟨Z164,Z4886,Z164,Z164⟩,⟨(R Z1287 u81 81),(R Z5815 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,Z7595,Z2295,Z2295⟩,Z3264⟩,⟨⟨Z406,(R (R Z5064 u84 84) u102 102),Z406,Z406⟩,⟨Z1500,(R (R Z6851 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u113 Z2621 113),(R (R Z7833 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3589⟩,⟨⟨Z618,(R Z5258 u84 84),Z618,Z618⟩,⟨(R u40 Z1824 40),(R (R Z7085 u24 24) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u127 Z2847 127),Z3861⟩,⟨⟨(R u79 Z790 79),Z5662,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z7481 u44 44) u108 108),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3071,(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4928 u84 84) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1337 90),Z6725,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u48 Z2350 48),Z7665,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3316 u112 112)⟩,⟨⟨Z472,Z5138,Z472,Z472⟩,⟨Z1542,Z6920,Z1542,Z1542⟩,Z2667,Z3632⟩,⟨⟨Z683,(R (R Z5283 u84 84) u102 102),Z683,Z683⟩,⟨(R (R Z1870 u104 104) u108 108),Z7118,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2911 u88 88) u104 104),Z4020⟩,⟨⟨Z978,Z5709,Z978,Z978⟩,⟨Z2108,(R (R Z7504 u24 24) u88 88),Z2108,Z2108⟩,(R Z3122 u108 108),(R Z4771 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5750,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2145,(R (R Z7528 u24 24) u88 88),Z2145,Z2145⟩,Z3195⟩,⟨⟨(R u86 Z281 86),(R Z5003 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1403,(R (R Z6793 u24 24) u88 88),Z1403,Z1403⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7718 u44 44) u108 108),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3434⟩,⟨⟨(R u79 Z539 79),Z5169,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2739 113),Z3756⟩,⟨⟨Z722,(R Z5478 u102 102),Z722,Z722⟩,⟨Z1934,(R (R Z7317 u24 24) u88 88),Z1934,Z1934⟩,(R Z2990 u26 26),Z4324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4867,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5794 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2184 u108 108),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3229⟩,⟨⟨(R u79 Z344 79),(R Z5028 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,Z6835,Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z7766,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521⟩,⟨⟨(R Z591 u44 44),(R Z5239 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1797,(R (R Z7054 u24 24) u88 88),Z1797,Z1797⟩,(R u86 Z2794 86),Z3817⟩,⟨⟨(R u15 Z761 15),Z5615,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7405 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3036 63),(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z185,Z4901,Z185,Z185⟩,⟨(R u90 Z1320 90),Z5835,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2326,Z7632,Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z434 65),(R Z5070 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R (R Z6869 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R Z7843 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R Z5265 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1831 40),(R (R Z7091 u24 24) u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2855,Z3868⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5671,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z7489 u24 24) u88 88),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R Z3095 u44 44),Z4750⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4935 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z6729,Z1369,Z1369⟩,⟨Z2358,(R (R Z7680 u44 44) u108 108),Z2358,Z2358⟩,Z3324⟩,⟨⟨(R Z485 u26 26),Z5143,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u86 Z1546 86),(R (R Z6947 u24 24) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2681,Z3639⟩,⟨⟨Z691,(R Z5296 u84 84),Z691,Z691⟩,⟨Z1912,(R (R Z7132 u44 44) u108 108),Z1912,Z1912⟩,(R u49 Z2929 49),Z4092⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5716,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2115,(R (R Z7509 u24 24) u88 88),Z2115,Z2115⟩,(R u63 Z3140 63),(R (R Z4775 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5754 u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2155,(R (R Z7535 u24 24) u88 88),Z2155,Z2155⟩,Z3208⟩,⟨⟨(R u15 Z308 15),Z5010,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R (R Z7726 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3454⟩,⟨⟨(R u79 Z550 79),Z5177,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1733,Z6997,Z1733,Z1733⟩,Z2750,Z3762⟩,⟨⟨(R u15 Z735 15),Z5587,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1938 40),(R (R Z7348 u44 44) u108 108),(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u90 Z2995 90),Z4476⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4873 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),(R Z5799 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7563 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z380,Z5040,Z380,Z380⟩,⟨(R Z1470 u31 31),Z6839,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2549 49),(R (R Z7782 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨Z605,(R Z5246 u84 84),Z605,Z605⟩,⟨Z1813,Z7066,Z1813,Z1813⟩,(R u63 Z2811 63),Z3842⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5636,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z2029 u111 111),(R (R Z7410 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3050 127),Z4640⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4911,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5851,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2339,Z7642,Z2339,Z2339⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z446 65),Z5116,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1530,(R (R Z6875 u44 44) u108 108),Z1530,Z1530⟩,⟨(R u113 Z2636 113),(R (R Z7847 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u79 Z657 79),(R Z5269 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1848,Z7097,Z1848,Z1848⟩,(R Z2881 u24 24),Z3880⟩,⟨⟨Z941,(R Z5677 u102 102),Z941,Z941⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,Z3106,Z4757⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4980,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,Z6742,Z1382,Z1382⟩,⟨(R u48 Z2362 48),Z7687,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3366⟩,⟨⟨(R u90 Z491 90),(R Z5148 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R (R Z2697 u84 84) u114 114),Z3647⟩,⟨⟨Z702,(R Z5310 u84 84),Z702,Z702⟩,⟨(R Z1920 u102 102),(R (R Z7158 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2946 113),(R Z4156 u102 102)⟩,⟨⟨Z1023,(R Z5720 u102 102),Z1023,Z1023⟩,⟨Z2122,(R (R Z7514 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3154 127),(R Z4783 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1053 86),Z5729,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,(R (R Z7520 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3166 127)⟩,⟨⟨Z262,Z4989,Z262,Z262⟩,⟨(R Z1392 u95 95),Z6777,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2381,Z7694,Z2381,Z2381⟩,Z3380⟩,⟨⟨(R u90 Z504 90),(R Z5157 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1657 u88 88) u95 95),Z6961,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,(R u49 Z2707 49),Z3668⟩,⟨⟨Z709,(R Z5455 u102 102),Z709,Z709⟩,⟨(R u40 Z1927 40),(R (R Z7307 u24 24) u88 88),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u113 Z2956 113),(R Z4216 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5765,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2170,(R (R Z7545 u24 24) u88 88),Z2170,Z2170⟩,Z3217⟩,⟨⟨(R u79 Z328 79),Z5020,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1426,Z6808,Z1426,Z1426⟩,⟨(R u113 Z2531 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨Z565,Z5191,Z565,Z565⟩,⟨(R (R Z1759 u102 102) u114 114),Z7012,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R Z2776 u22 22),Z3771⟩,⟨⟨(R u79 Z747 79),Z5601,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R (R Z7389 u44 44) u108 108),Z1943,Z1943⟩,(R u90 Z3004 90),(R Z4520 u102 102)⟩⟩,⟨⟨⟨Z159,Z4881,Z159,Z159⟩,⟨(R u90 Z1268 90),(R Z5808 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7583 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5061 u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1496 u95 95),Z6845,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2607 49),(R (R Z7809 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3561⟩,⟨⟨(R Z615 u108 108),(R Z5255 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u40 Z1819 40),(R (R Z7082 u24 24) u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u127 Z2840 127),Z3854⟩,⟨⟨(R u79 Z786 79),Z5656,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z7451,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R u127 Z3062 127),Z4738⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4925 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6720,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2347 u111 111),Z7651,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3295 127)⟩,⟨⟨Z455,Z5131,Z455,Z455⟩,⟨(R u90 Z1539 90),Z6881,(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2664,Z3618⟩,⟨⟨Z671,(R (R Z5277 u84 84) u102 102),Z671,Z671⟩,⟨(R Z1867 u104 104),Z7114,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2908 u88 88) u104 104),Z3946⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5706,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2084,(R (R Z7501 u24 24) u88 88),Z2084,Z2084⟩,Z3119,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u81 81),Z5736,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2142,(R (R Z7525 u24 24) u88 88),Z2142,Z2142⟩,Z3188⟩,⟨⟨(R Z272 u22 22),(R Z4993 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1400,(R (R Z6788 u44 44) u108 108),Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7707 u44 44) u108 108),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3418⟩,⟨⟨(R u15 Z518 15),(R Z5162 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2732 113),Z3716⟩,⟨⟨Z718,Z5466,Z718,Z718⟩,⟨Z1931,(R (R Z7314 u24 24) u88 88),Z1931,Z1931⟩,Z2977,(R Z4248 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5789 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2180,(R (R Z7556 u24 24) u88 88),Z2180,Z2180⟩,Z3226⟩,⟨⟨(R u79 Z340 79),(R Z5024 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1436 90),Z6829,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3512⟩,⟨⟨(R Z588 u44 44),(R Z5236 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1783,(R (R Z7029 u44 44) u108 108),Z1783,Z1783⟩,Z2781,Z3810⟩,⟨⟨Z758,(R Z5608 u102 102),Z758,Z758⟩,⟨(R u40 Z1984 40),(R (R Z7399 u24 24) u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3018,(R Z4556 u102 102)⟩⟩,⟨⟨⟨Z172,Z4887,Z172,Z172⟩,⟨(R u90 Z1315 90),(R Z5816 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2300,(R (R Z7624 u44 44) u108 108),Z2300,Z2300⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z414 1),(R Z5065 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,Z6853,Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R (R Z7834 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3591⟩,⟨⟨(R u15 Z621 15),(R (R Z5259 u84 84) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1825 40),(R (R Z7087 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u127 Z2849 127),Z3863⟩,⟨⟨(R u79 Z792 79),(R Z5663 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z2040 40),(R (R Z7482 u44 44) u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3086,Z4744⟩⟩,⟨⟨⟨Z218,(R Z4929 u84 84),Z218,Z218⟩,⟨Z1341,(R (R Z6726 u44 44) u108 108),Z1341,Z1341⟩,⟨(R u48 Z2351 48),(R (R Z7673 u44 44) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3317⟩,⟨⟨(R Z482 u26 26),(R Z5139 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z6927 u44 44) u108 108),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,Z2670,Z3633⟩,⟨⟨Z688,(R (R Z5284 u84 84) u102 102),Z688,Z688⟩,⟨Z1894,(R (R Z7123 u44 44) u108 108),Z1894,Z1894⟩,Z2912,(R Z4056 u84 84)⟩,⟨⟨Z979,Z5710,Z979,Z979⟩,⟨Z2110,(R (R Z7506 u24 24) u88 88),Z2110,Z2110⟩,(R Z3123 u108 108),(R Z4772 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4846,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1110 86),Z5751,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2146,(R (R Z7529 u24 24) u88 88),Z2146,Z2146⟩,Z3196⟩,⟨⟨(R u86 Z287 86),Z5004,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1404,(R (R Z6794 u24 24) u88 88),Z1404,Z1404⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z7723 u44 44) u108 108),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3437⟩,⟨⟨(R u79 Z543 79),Z5171,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6987 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2743 113),Z3758⟩,⟨⟨Z723,Z5481,Z723,Z723⟩,⟨(R u40 Z1935 40),(R (R Z7319 u24 24) u88 88),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R Z2991 u26 26),Z4340⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4868 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z5795 u102 102),Z1235,Z1235⟩,⟨(R Z2185 u108 108),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z346 79),Z5033,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,Z6836,Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z7767,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3522⟩,⟨⟨Z593,(R Z5240 u84 84),Z593,Z593⟩,⟨Z1798,Z7058,Z1798,Z1798⟩,(R (R Z2800 u102 102) u114 114),Z3823⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5617 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3037 63),(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4902,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5836,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2327,(R (R Z7638 u44 44) u108 108),Z2327,Z2327⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u65 Z437 65),(R Z5071 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6872,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),(R (R Z7844 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3598⟩,⟨⟨(R u79 Z647 79),(R Z5266 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1834,(R (R Z7092 u24 24) u88 88),Z1834,Z1834⟩,Z2859,Z3874⟩,⟨⟨Z917,(R Z5672 u102 102),Z917,Z917⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z7490 u24 24) u88 88),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,(R Z3096 u44 44),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4936 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,(R (R Z6734 u24 24) u88 88),Z1370,Z1370⟩,⟨(R u48 Z2359 48),(R (R Z7681 u44 44) u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3325⟩,⟨⟨Z486,Z5145,Z486,Z486⟩,⟨Z1606,(R (R Z6948 u24 24) u88 88),Z1606,Z1606⟩,Z2690,Z3641⟩,⟨⟨Z693,(R Z5297 u84 84),Z693,Z693⟩,⟨Z1913,Z7135,Z1913,Z1913⟩,(R u49 Z2932 49),Z4116⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5717 u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2116,(R (R Z7510 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3151 127),(R Z4776 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4850 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5758 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2156,(R (R Z7536 u24 24) u88 88),Z2156,Z2156⟩,Z3209⟩,⟨⟨(R u15 Z315 15),Z5011,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1414,(R (R Z6802 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z7728,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨(R u79 Z551 79),Z5180,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1734,Z6998,Z1734,Z1734⟩,Z2753,Z3763⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5589 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u40 Z1939 40),Z7356,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z2997,(R Z4480 u102 102)⟩⟩,⟨⟨⟨Z139,(R Z4874 u102 102),Z139,Z139⟩,⟨(R u90 Z1262 90),(R Z5800 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7564 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3248 127)⟩,⟨⟨Z390,Z5050,Z390,Z390⟩,⟨(R Z1471 u31 31),Z6840,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2594,(R (R Z7788 u44 44) u108 108),Z2594,Z2594⟩,Z3553⟩,⟨⟨Z608,(R Z5247 u84 84),Z608,Z608⟩,⟨Z1814,Z7067,Z1814,Z1814⟩,(R u63 Z2815 63),Z3845⟩,⟨⟨(R u15 Z766 15),Z5652,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2031 40),Z7421,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u127 Z3051 127),Z4648⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4912 u102 102),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R u90 Z1326 90),Z5868,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2342 u111 111),Z7644,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z447 65),(R Z5118 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z6876 u44 44) u108 108),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2645,(R (R Z7848 u44 44) u108 108),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R u79 Z658 79),(R Z5270 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,Z7105,Z1854,Z1854⟩,Z2886,Z3881⟩,⟨⟨Z960,(R Z5678 u102 102),Z960,Z960⟩,⟨(R u40 Z2049 40),(R (R Z7497 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3108,Z4758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4981,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1387,Z6744,Z1387,Z1387⟩,⟨(R u48 Z2363 48),Z7688,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3372⟩,⟨⟨(R u90 Z495 90),Z5149,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z6955 u24 24) u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R (R Z2699 u84 84) u114 114),Z3649⟩,⟨⟨Z703,(R Z5311 u84 84),Z703,Z703⟩,⟨(R Z1922 u102 102),(R (R Z7164 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2947 113),Z4160⟩,⟨⟨(R Z1046 u22 22),(R Z5722 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,(R (R Z7516 u24 24) u88 88),Z2128,Z2128⟩,(R u127 Z3162 127),(R Z4804 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4829 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1057 86),Z5731,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R (R Z7521 u24 24) u88 88),Z2135,Z2135⟩,Z3175⟩,⟨⟨(R Z268 u22 22),Z4990,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1393 u95 95),(R (R Z6779 u24 24) u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,Z7695,Z2384,Z2384⟩,Z3412⟩,⟨⟨(R Z507 u66 66),(R Z5158 u102 102),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1659,Z6972,Z1659,Z1659⟩,(R u49 Z2719 49),Z3690⟩,⟨⟨Z710,Z5457,Z710,Z710⟩,⟨(R u40 Z1928 40),(R (R Z7308 u24 24) u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u113 Z2958 113),(R (R Z4220 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5771,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2171,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2171,Z2171⟩,Z3220⟩,⟨⟨(R u79 Z331 79),(R Z5021 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1430,Z6819,Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨Z567,Z5192,Z567,Z567⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z7014,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,(R Z2777 u22 22),Z3773⟩,⟨⟨(R u79 Z748 79),Z5605,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R (R Z7390 u44 44) u108 108),Z1944,Z1944⟩,(R u90 Z3007 90),Z4524⟩⟩,⟨⟨⟨Z160,Z4882,Z160,Z160⟩,⟨(R u90 Z1271 90),(R Z5810 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7586,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5062 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1497 u95 95),Z6846,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2608 49),(R (R Z7810 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3572⟩,⟨⟨(R Z616 u108 108),(R Z5256 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1821,(R (R Z7083 u24 24) u88 88),Z1821,Z1821⟩,(R u127 Z2841 127),Z3858⟩,⟨⟨(R u79 Z787 79),Z5660,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z2036 40),(R (R Z7456 u44 44) u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3063 127),Z4740⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4926 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z6721,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2348,(R (R Z7655 u44 44) u108 108),Z2348,Z2348⟩,(R u127 Z3297 127)⟩,⟨⟨Z459,Z5135,Z459,Z459⟩,⟨(R u86 Z1540 86),Z6883,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2665,Z3619⟩,⟨⟨Z676,(R (R Z5278 u84 84) u102 102),Z676,Z676⟩,⟨(R Z1868 u108 108),Z7115,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2909 u88 88) u104 104),Z4008⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5707,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2096,(R (R Z7502 u24 24) u88 88),Z2096,Z2096⟩,(R Z3120 u108 108),Z4766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5737,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2143,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2143,Z2143⟩,Z3190⟩,⟨⟨(R Z273 u22 22),Z5001,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1401,Z6789,Z1401,Z1401⟩,⟨(R Z2397 u112 112),Z7708,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3420⟩,⟨⟨(R u15 Z519 15),(R Z5163 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6979,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2733 113),Z3719⟩,⟨⟨Z720,(R Z5473 u102 102),Z720,Z720⟩,⟨Z1932,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z1932,Z1932⟩,(R Z2987 u26 26),(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4865,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5791 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2182,Z2182⟩,Z3227⟩,⟨⟨(R u79 Z341 79),(R Z5026 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1439,Z6830,Z1439,Z1439⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7762 u44 44) u108 108),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3515⟩,⟨⟨(R Z589 u44 44),(R Z5237 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1788,Z7032,Z1788,Z1788⟩,(R u86 Z2783 86),Z3813⟩,⟨⟨(R u15 Z759 15),Z5610,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,(R (R Z7400 u24 24) u88 88),Z2015,Z2015⟩,(R u63 Z3024 63),Z4560⟩⟩,⟨⟨⟨Z174,Z4888,Z174,Z174⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5820,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2301,(R (R Z7625 u44 44) u108 108),Z2301,Z2301⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u1 Z415 1),(R Z5066 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R (R Z6858 u44 44) u108 108),Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z7835 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3593⟩,⟨⟨(R u15 Z622 15),(R Z5260 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1828,(R (R Z7089 u24 24) u88 88),Z1828,Z1828⟩,(R u127 Z2850 127),Z3864⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5669,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z7486,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,(R Z3092 u44 44),Z4748⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4930 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z6727,Z1343,Z1343⟩,⟨(R u48 Z2352 48),(R (R Z7678 u44 44) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3318⟩,⟨⟨(R Z483 u26 26),Z5140,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6929,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,Z2678,Z3635⟩,⟨⟨Z689,(R Z5289 u84 84),Z689,Z689⟩,⟨Z1896,Z7126,Z1896,Z1896⟩,(R u49 Z2920 49),Z4080⟩,⟨⟨Z980,Z5714,Z980,Z980⟩,⟨Z2112,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2112,Z2112⟩,(R u63 Z3127 63),(R Z4773 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4847,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 Z1112 86),Z5752,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2153,(R (R Z7530 u24 24) u88 88),Z2153,Z2153⟩,Z3197⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z5005,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1411,(R (R Z6795 u24 24) u88 88),Z1411,Z1411⟩,⟨(R u49 Z2510 49),(R (R Z7724 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3451⟩,⟨⟨(R u79 Z544 79),Z5173,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6993,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3759⟩,⟨⟨(R u15 Z727 15),Z5491,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1936 40),(R (R Z7338 u44 44) u108 108),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2992,Z4368⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4869 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1257 u26 26),(R Z5796 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2186 u108 108),(R (R Z7561 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3237 63)⟩,⟨⟨Z353,Z5034,Z353,Z353⟩,⟨Z1464,Z6837,Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z7768,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨Z599,(R Z5244 u84 84),Z599,Z599⟩,⟨Z1799,Z7062,Z1799,Z1799⟩,Z2806,Z3830⟩,⟨⟨(R u15 Z763 15),(R Z5618 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7407 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3045 127),(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4909,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5846,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2329,Z7639,Z2329,Z2329⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z440 65),(R Z5072 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6873,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),(R (R Z7845 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3602⟩,⟨⟨(R u79 Z648 79),(R Z5267 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1837 40),(R (R Z7093 u24 24) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u40 Z2865 40),Z3875⟩,⟨⟨Z922,(R Z5673 u102 102),Z922,Z922⟩,⟨(R u40 Z2046 40),(R (R Z7491 u24 24) u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z3097 u44 44),Z4755⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4957 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,Z6737,Z1375,Z1375⟩,⟨(R u48 Z2360 48),Z7683,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3326⟩,⟨⟨(R u90 Z488 90),Z5146,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1629 u31 31),(R (R Z6949 u24 24) u88 88),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R (R Z2695 u84 84) u114 114),Z3642⟩,⟨⟨Z694,(R Z5300 u84 84),Z694,Z694⟩,⟨(R Z1918 u102 102),Z7136,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2940 113),(R Z4124 u84 84)⟩,⟨⟨(R Z995 u24 24),(R Z5718 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2119,(R (R Z7511 u24 24) u88 88),Z2119,Z2119⟩,(R u127 Z3152 127),(R Z4781 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4851,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),(R Z5759 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2167,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2167,Z2167⟩,Z3211⟩,⟨⟨(R u15 Z317 15),(R Z5012 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1421 90),(R (R Z6803 u24 24) u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2519 49),Z7732,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3458⟩,⟨⟨(R u79 Z555 79),Z5184,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1735,Z6999,Z1735,Z1735⟩,Z2756,Z3764⟩,⟨⟨(R u79 Z742 79),Z5596,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1940 40),Z7361,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u90 Z2998 90),Z4484⟩⟩,⟨⟨⟨Z141,(R Z4875 u102 102),Z141,Z141⟩,⟨(R u90 Z1264 90),(R Z5801 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7565 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z400 u88 88),Z5054,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1473 u31 31),Z6842,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7789 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3557⟩,⟨⟨Z612,(R Z5248 u84 84),Z612,Z612⟩,⟨Z1815,(R (R Z7068 u24 24) u88 88),Z1815,Z1815⟩,(R u63 Z2826 63),Z3847⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5653,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z7434,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,(R u127 Z3056 127),Z4668⟩⟩,⟨⟨⟨Z194,Z4918,Z194,Z194⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6713,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2343 u111 111),(R (R Z7647 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1533 90),(R (R Z6877 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2647,Z7852,Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u79 Z659 79),(R Z5274 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1860,Z7107,Z1860,Z1860⟩,Z2896,Z3882⟩,⟨⟨Z961,(R Z5679 u102 102),Z961,Z961⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z7498 u24 24) u88 88),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,Z3112,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4982 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1388 u95 95),Z6747,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2364 48),Z7689,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3375⟩,⟨⟨(R u90 Z497 90),Z5154,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z6956 u24 24) u88 88),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,Z2700,Z3661⟩,⟨⟨Z704,(R Z5312 u84 84),Z704,Z704⟩,⟨Z1923,(R (R Z7165 u44 44) u108 108),Z1923,Z1923⟩,(R u113 Z2952 113),(R Z4204 u84 84)⟩,⟨⟨(R Z1048 u22 22),(R Z5723 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2130,Z2130⟩,(R u127 Z3163 127),Z4810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24496 ok24496)
