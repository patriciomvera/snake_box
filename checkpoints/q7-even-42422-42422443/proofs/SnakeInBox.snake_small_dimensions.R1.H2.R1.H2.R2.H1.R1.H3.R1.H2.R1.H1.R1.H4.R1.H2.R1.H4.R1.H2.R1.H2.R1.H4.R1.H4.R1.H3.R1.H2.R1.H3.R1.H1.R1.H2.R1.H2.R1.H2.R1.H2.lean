import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s9700 : Store4 := (node (node (node (node (node (lf 90119) (lf 110016824881924623227781164) (lf 1008919579114192960) (lf 90119)) (node (lf 88859811084653856798556166) (lf 2105535) (lf 127550328602644) (lf 88859811084653856798556166)) (node (lf 126458200129735) (lf 3539325) (lf 126458200129735) (lf 126458200129735)) (node (lf 9224371956382669815962) (lf 109964048203816) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10035389081661512728588) (lf 2056435) (lf 131956428636244) (lf 10035389081661512728588)) (node (lf 59927477723149) (lf 17249018081) (lf 1044928579018293290) (lf 59927477723149)) (node (lf 5167996941) (lf 1008919575892967440) (lf 5167996941) (lf 5167996941)) (node (lf 9298167940976811278492) (lf 1117005965339246632) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 51129237020685) (lf 2039929) (lf 127550328602632) (lf 51129237020685)) (node (lf 66524816023607) (lf 3162407) (lf 111057922818122) (lf 66524816023607)) (node (lf 8781650092016033906830) (lf 7527136358968959959068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16242262246) (lf 1116992771199516716) (lf 16242262246) (lf 16242262246))) (node (node (lf 1564823) (lf 16980598971) (lf 127550328602636) (lf 1564823)) (node (lf 532543) (lf 3318163) (lf 532543) (lf 532543)) (node (lf 9076798002144061472918) (lf 112155286667304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905372803303) (lf 136354475212844) (lf 136905372803303) (lf 136905372803303)))) (node (node (node (lf 145138219294726) (lf 16175194319) (lf 123159128375374) (lf 145138219294726)) (node (lf 15436529831) (lf 1958079) (lf 120952453726228) (lf 15436529831)) (node (lf 15571026121) (lf 109960826781712) (lf 15571026121) (lf 15571026121)) (node (lf 68725718605853) (lf 1080969471201902632) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 5838921751) (lf 16980582643) (lf 1135039062526099568) (lf 5838921751)) (node (lf 131403384971407) (lf 17248821441) (lf 7248248888) (lf 131403384971407)) (node (lf 59928820162573) (lf 1135030261064368144) (lf 59928820162573) (lf 59928820162573)) (node (lf 778327) (lf 1117010363385823272) (lf 778327) (lf 778327))) (node (node (lf 10738704538) (lf 113643749955258445145505848) (lf 7248412680) (lf 10738704538)) (node (lf 137451705688218) (lf 3522881) (lf 137451705688218) (lf 137451705688218)) (node (lf 62127843418129) (lf 918820091528314908) (lf 62127843418129) (lf 62127843418129)) (node (lf 7047274535) (lf 123158187737132) (lf 7047274535) (lf 7047274535))) (node (node (lf 4362346525) (lf 68726792364093) (lf 127550328635404) (lf 4362346525)) (node (lf 1564847) (lf 3244397) (lf 1564847) (lf 1564847)) (node (lf 15101272279) (lf 136347495268392) (lf 15101272279) (lf 15101272279)) (node (lf 136355549880520) (lf 864791189650931766) (lf 136355549880520) (lf 136355549880520)))) (node (node (node (lf 42334217707533) (lf 16040714415) (lf 138553499123836) (lf 42334217707533)) (node (lf 57728185999369) (lf 8658067521) (lf 91266713321510) (lf 57728185999369)) (node (lf 129207314800843) (lf 1080943082922639376) (lf 129207314800843) (lf 129207314800843)) (node (lf 139103322218715) (lf 119860189937704) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1310870) (lf 16913465586) (lf 127550328242184) (lf 1310870)) (node (lf 12886327440) (lf 3211529) (lf 1044950569250865208) (lf 12886327440)) (node (lf 14765629642) (lf 1080949679992406044) (lf 14765629642) (lf 14765629642)) (node (lf 1827031) (lf 131956428636200) (lf 1827031) (lf 1827031))) (node (node (lf 1319067) (lf 17249018089) (lf 5368872972) (lf 1319067)) (node (lf 68723839311931) (lf 3227973) (lf 68723839311931) (lf 68723839311931)) (node (lf 16242098387) (lf 9150503880653881835548) (lf 16242098387) (lf 16242098387)) (node (lf 15638257831) (lf 15034023980) (lf 15638257831) (lf 15638257831))) (node (node (lf 15100813469) (lf 17249050845) (lf 115454224498700) (lf 15100813469)) (node (lf 11806492703664705568800) (lf 3252619) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16711885001) (lf 918834384642424872) (lf 16711885001) (lf 16711885001)) (node (lf 16040943787) (lf 864793388674187322) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13892968591) (lf 16175194345) (lf 1135030265090900044) (lf 13892968591)) (node (lf 15704998059) (lf 17249050865) (lf 93463857528874) (lf 15704998059)) (node (lf 128657491869899) (lf 864770298930003984) (lf 128657491869899) (lf 128657491869899)) (node (lf 123709890863261) (lf 138551887888424) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 3959660571) (lf 16577880247) (lf 91266713174024) (lf 3959660571)) (node (lf 104465886920854) (lf 3522833) (lf 120952453726268) (lf 104465886920854)) (node (lf 1071978770998051014) (lf 123155771654172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 876645) (lf 1135039055815114792) (lf 876645) (lf 876645))) (node (node (lf 1826977) (lf 8389615675) (lf 93463857414156) (lf 1826977)) (node (lf 35738221912093) (lf 3408207) (lf 35738221912093) (lf 35738221912093)) (node (lf 103367511432038939215151126) (lf 100059182366760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15503777959) (lf 15033073708) (lf 15503777959) (lf 15503777959))) (node (node (lf 15100813457) (lf 1007727) (lf 120953527566348) (lf 15100813457)) (node (lf 21744091220) (lf 3219847) (lf 21744091220) (lf 21744091220)) (node (lf 121510733439179) (lf 864793387331960872) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727060930605) (lf 1080973874617516096) (lf 68727060930605) (lf 68727060930605))))) (node (node (node (node (lf 2617319431) (lf 7584211023) (lf 1080969471202066496) (lf 2617319431)) (node (lf 127005875364007) (lf 2056439) (lf 7248216084) (lf 127005875364007)) (node (lf 126458200178887) (lf 3383707) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810525) (lf 918839882200645672) (lf 1810525) (lf 1810525))) (node (node (lf 10738606222) (lf 1990867) (lf 1080987070233444438) (lf 10738606222)) (node (lf 1433647) (lf 17249018049) (lf 93465736773674) (lf 1433647)) (node (lf 6241787981) (lf 1116971880478834704) (lf 6241787981) (lf 6241787981)) (node (lf 1135028616763637916) (lf 131948912214056) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 51131384569877) (lf 13872528070710259417176) (lf 7248216072) (lf 51131384569877)) (node (lf 66524279136297) (lf 3162411) (lf 115455969345616) (lf 66524279136297)) (node (lf 62127843434573) (lf 864776895999770652) (lf 62127843434573) (lf 62127843434573)) (node (lf 860261) (lf 102260219002924) (lf 860261) (lf 860261))) (node (node (lf 1826967) (lf 16846250203) (lf 7248216076) (lf 1826967)) (node (lf 1581247) (lf 3514795) (lf 1581247) (lf 1581247)) (node (lf 1777753) (lf 5637505064) (lf 1777753) (lf 1777753)) (node (lf 132506789404873) (lf 138553498501164) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 2885787659) (lf 16175194287) (lf 131954818023508) (lf 2885787659)) (node (lf 31338833174537) (lf 9445859000902036996286) (lf 7248412692) (lf 31338833174537)) (node (lf 50033081294923) (lf 918813493921382416) (lf 50033081294923) (lf 50033081294923)) (node (lf 68725718556701) (lf 1135012667535654952) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1499287) (lf 2040051) (lf 91262015340552) (lf 1499287)) (node (lf 8781505959233624260750) (lf 3187075) (lf 120952453726264) (lf 8781505959233624260750)) (node (lf 7315628109) (lf 109961632088092) (lf 7315628109) (lf 7315628109)) (node (lf 778319) (lf 123159932780584) (lf 778319) (lf 778319))) (node (node (lf 14765236378) (lf 13872528070709319761976) (lf 127550597431304) (lf 14765236378)) (node (lf 1126004372998013082) (lf 3547567) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728595) (lf 7896125283639350624284) (lf 1728595) (lf 1728595)) (node (lf 16040927463) (lf 1116998268757737516) (lf 16040927463) (lf 16040927463))) (node (node (lf 4362346513) (lf 14020102025499227422780) (lf 108857020432396) (lf 4362346513)) (node (lf 1581121) (lf 3309933) (lf 1581121) (lf 1581121)) (node (lf 14564384969) (lf 138546786959400) (lf 14564384969) (lf 14564384969)) (node (lf 1925227) (lf 1117002670965456950) (lf 1925227) (lf 1925227)))) (node (node (node (lf 42334217805837) (lf 1974385) (lf 1008919579919499340) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8658034801) (lf 1044926379994873894) (lf 90068884478223274941366282)) (node (lf 119860593524939) (lf 1116971880478474256) (lf 119860593524939) (lf 119860593524939)) (node (lf 139103053766861) (lf 15034023976) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1769622) (lf 8121147479) (lf 4026695688) (lf 1769622)) (node (lf 16107552912) (lf 3326217) (lf 115455969345592) (lf 16107552912)) (node (lf 1679562) (lf 1116978477548240924) (lf 1679562) (lf 1679562)) (node (lf 1827023) (lf 136354475212840) (lf 1827023) (lf 1827023))) (node (node (lf 1319063) (lf 16712016089) (lf 91263223513100) (lf 1319063)) (node (lf 33539064438813) (lf 3293509) (lf 33539064438813) (lf 33539064438813)) (node (lf 16242131155) (lf 1080987066341130268) (lf 16242131155) (lf 16242131155)) (node (lf 16040911047) (lf 131954818023468) (lf 16040911047) (lf 16040911047))) (node (node (lf 1319057) (lf 140754468946140) (lf 120952453726220) (lf 1319057)) (node (lf 140750441922720) (lf 3506553) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117015867454570696) (lf 100061195714600) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250187) (lf 1008911882130030650) (lf 16846250187) (lf 16846250187)))) (node (node (node (lf 113261375783055) (lf 17248952553) (lf 1080987069696573518) (lf 113261375783055)) (node (lf 33538124898317) (lf 17249050849) (lf 93465736577066) (lf 33538124898317)) (node (lf 1679437) (lf 1008911879311458320) (lf 1679437) (lf 1679437)) (node (lf 139103322218653) (lf 123158993141800) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 6107144219) (lf 16577781943) (lf 93463857414152) (lf 6107144219)) (node (lf 135252682399910) (lf 3326229) (lf 127550328799292) (lf 135252682399910)) (node (lf 999912930287337614) (lf 1080949679992438812) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1925351) (lf 1135043453861691432) (lf 1925351) (lf 1925351))) (node (node (lf 1269911) (lf 16980599027) (lf 4026990604) (lf 1269911)) (node (lf 68723839311917) (lf 3490135) (lf 68723839311917) (lf 68723839311917)) (node (lf 119311441748167) (lf 102258474057768) (lf 119311441748167) (lf 119311441748167)) (node (lf 1908841) (lf 136347495596076) (lf 1908841) (lf 1908841))) (node (node (lf 15101075617) (lf 2105595) (lf 91263491948564) (lf 15101075617)) (node (lf 1468229559387742214) (lf 3375485) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 138003542139083) (lf 981886979388424232) (lf 138003542139083) (lf 138003542139083)) (node (lf 62129722466349) (lf 1117002671636545600) (lf 62129722466349) (lf 62129722466349))))) (node (node (node (node (lf 4764803079) (lf 16175194347) (lf 1116998268757901376) (lf 4764803079)) (node (lf 12215238823) (lf 2056431) (lf 5369200660) (lf 12215238823)) (node (lf 128107668906183) (lf 702640709391581200) (lf 128107668906183) (lf 128107668906183)) (node (lf 51133398294557) (lf 105558753935400) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 5570207763) (lf 16577880275) (lf 1080987070501879898) (lf 5570207763)) (node (lf 11745452199) (lf 17248952545) (lf 5369200696) (lf 11745452199)) (node (lf 7315529805) (lf 1080987065535823888) (lf 7315529805) (lf 7315529805)) (node (lf 1135030266232406172) (lf 136347495596072) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 51131384569869) (lf 13872528070710259286072) (lf 115454224334856) (lf 51131384569869)) (node (lf 66524816023593) (lf 3350935) (lf 120953527566416) (lf 66524816023593)) (node (lf 44535523155985) (lf 1008911880116764700) (lf 44535523155985) (lf 44535523155985)) (node (lf 893029) (lf 123157785034796) (lf 893029) (lf 893029))) (node (node (lf 8191210140627507527822) (lf 16846119099) (lf 5369200652) (lf 8191210140627507527822)) (node (lf 1564859) (lf 3178857) (lf 1564859) (lf 1564859)) (node (lf 66526426882133) (lf 15032746024) (lf 66526426882133) (lf 66526426882133)) (node (lf 136355549880550) (lf 900825490804703286) (lf 136355549880550) (lf 136355549880550)))) (node (node (node (lf 24740957921293) (lf 16040943823) (lf 131956429357168) (lf 24740957921293)) (node (lf 57728185999399) (lf 8658067577) (lf 91263492096038) (lf 57728185999399)) (node (lf 120410416455883) (lf 79170474672144) (lf 120410416455883) (lf 120410416455883)) (node (lf 68725718491165) (lf 112163608428584) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1761431) (lf 2072819) (lf 3758194696) (lf 1761431)) (node (lf 12953444497) (lf 3219847) (lf 127550328799288) (lf 12953444497)) (node (lf 6241755149) (lf 918820090991149084) (lf 6241755149) (lf 6241755149)) (node (lf 1843423) (lf 1080983764853276712) (lf 1843423) (lf 1843423))) (node (node (lf 14765260957) (lf 16712130793) (lf 93461307097100) (lf 14765260957)) (node (lf 35738222026797) (lf 3178821) (lf 35738222026797) (lf 35738222026797)) (node (lf 50033618231379) (lf 1008918477186629660) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577798375) (lf 112163608428588) (lf 16577798375) (lf 16577798375))) (node (node (lf 1319069) (lf 114852675792889672121417788) (lf 111056043720716) (lf 1319069)) (node (lf 96718788228421268288241696) (lf 3506545) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15101272265) (lf 1116988373152940072) (lf 15101272265) (lf 15101272265)) (node (lf 7315742763) (lf 9150503894947532996662) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 9887797121270329483274) (lf 13577380161132323242064) (lf 1080987069562355788) (lf 9887797121270329483274)) (node (lf 12483674283) (lf 8658034753) (lf 1044926380263669798) (lf 12483674283)) (node (lf 128656686547147) (lf 109960826814480) (lf 128656686547147) (lf 128656686547147)) (node (lf 139103053766813) (lf 131954818023464) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 14496825494) (lf 7986667575) (lf 91263223513096) (lf 14496825494)) (node (lf 131954281660560) (lf 3326221) (lf 127550597431352) (lf 131954281660560)) (node (lf 1802445) (lf 109961632120860) (lf 1802445) (lf 1802445)) (node (lf 1153045214564941984) (lf 138553498501160) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1319055) (lf 141303956185305) (lf 1044926379994693644) (lf 1319055)) (node (lf 68723570860077) (lf 3342661) (lf 68723570860077) (lf 68723570860077)) (node (lf 5704933397) (lf 1117015863360159772) (lf 5704933397) (lf 5704933397)) (node (lf 16040911015) (lf 123158993141804) (lf 16040911015) (lf 16040911015))) (node (node (lf 1581217) (lf 1056891) (lf 127550328799244) (lf 1581217)) (node (lf 21743960140) (lf 3539321) (lf 21743960140) (lf 21743960140)) (node (lf 104576584825608357357961242) (lf 123157516566568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250155) (lf 1080987068354396218) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1187857) (lf 140753663541480) (lf 1117015866715603022) (lf 1187857)) (node (lf 59927477723179) (lf 17249050817) (lf 93463857561642) (lf 59927477723179)) (node (lf 5436448843) (lf 123158725263376) (lf 5436448843) (lf 5436448843)) (node (lf 1008927827197264028) (lf 1117004865827602472) (lf 1008927827197264028) (lf 1008927827197264028))) (node (node (lf 14698373275) (lf 16577650871) (lf 4026990600) (lf 14698373275)) (node (lf 135252682399894) (lf 3490077) (lf 7248412732) (lf 135252682399894)) (node (lf 1071978770998050958) (lf 837755298235498524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990887) (lf 864791188308672556) (lf 1990887) (lf 1990887))) (node (node (lf 1269903) (lf 16980599019) (lf 5369167884) (lf 1269903)) (node (lf 68723839311901) (lf 3359067) (lf 68723839311901) (lf 68723839311901)) (node (lf 119311441649815) (lf 105557411594280) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528037642281) (lf 123159664312364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 319523) (lf 2105591) (lf 93462515236884) (lf 319523)) (node (lf 118211393167559) (lf 3416479) (lf 118211393167559) (lf 118211393167559)) (node (lf 121510733373595) (lf 1080966172666970152) (lf 121510733373595) (lf 121510733373595)) (node (lf 110016824881924623630434348) (lf 1008918479602548800) (lf 110016824881924623630434348) (lf 110016824881924623630434348))))) (node (node (node (node (lf 1188972292932182022) (lf 16175194343) (lf 123158994157644) (lf 1188972292932182022)) (node (lf 15436464295) (lf 2023663) (lf 7248248852) (lf 15436464295)) (node (lf 15570903238) (lf 7526974222785304559632) (lf 15570903238) (lf 15570903238)) (node (lf 51133398229021) (lf 123158187737128) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 151738241949714) (lf 16846315731) (lf 1117024664016584816) (lf 151738241949714)) (node (lf 96218744414351) (lf 17248952513) (lf 127550328635448) (lf 96218744414351)) (node (lf 5436448781) (lf 1117015862554853392) (lf 5436448781) (lf 5436448781)) (node (lf 778331) (lf 1080981565829988392) (lf 778331) (lf 778331))) (node (node (lf 85837127663781805736280076) (lf 13872496543862660726840) (lf 127550328635400) (lf 85837127663781805736280076)) (node (lf 137451705688234) (lf 3506497) (lf 127550597431376) (lf 137451705688234)) (node (lf 62127843434513) (lf 918844285615964188) (lf 62127843434513) (lf 62127843434513)) (node (lf 7047274567) (lf 105558753935404) (lf 7047274567) (lf 7047274567))) (node (node (lf 2214830097) (lf 2072701) (lf 115454224334860) (lf 2214830097)) (node (lf 1564855) (lf 3211625) (lf 1564855) (lf 1564855)) (node (lf 123709622509769) (lf 131948911886376) (lf 123709622509769) (lf 123709622509769)) (node (lf 136355080093896) (lf 7527136373262611120182) (lf 136355080093896) (lf 136355080093896)))) (node (node (node (lf 42333143965709) (lf 16040911055) (lf 136354475868280) (lf 42333143965709)) (node (lf 57727112241161) (lf 8658067569) (lf 91264834273318) (lf 57727112241161)) (node (lf 129207314784459) (lf 123154966315024) (lf 129207314784459) (lf 129207314784459)) (node (lf 123709890977997) (lf 113263120072744) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 14429905047) (lf 2072825) (lf 5368807432) (lf 14429905047)) (node (lf 16174817455) (lf 3178761) (lf 7248412728) (lf 16174817455)) (node (lf 7315496973) (lf 123155771621404) (lf 7315496973) (lf 7315496973)) (node (lf 1827035) (lf 1117012562409111592) (lf 1827035) (lf 1827035))) (node (node (lf 221199) (lf 136905775456473) (lf 4026695692) (lf 221199)) (node (lf 35738222026781) (lf 3195205) (lf 35738222026781) (lf 35738222026781)) (node (lf 133055538446547) (lf 8855355975473992138780) (lf 133055538446547) (lf 133055538446547)) (node (lf 15638257863) (lf 113263120072748) (lf 15638257863) (lf 15638257863))) (node (node (lf 12953329821) (lf 16980599005) (lf 111057922768908) (lf 12953329821)) (node (lf 11806492703664705601568) (lf 3539313) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16711950553) (lf 109963377033256) (lf 16711950553) (lf 16711950553)) (node (lf 16040943819) (lf 1116992771199762486) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 5301739535) (lf 13577380161132323209296) (lf 1117015866581385292) (lf 5301739535)) (node (lf 15704899755) (lf 8657969217) (lf 93462515351594) (lf 15704899755)) (node (lf 128657491853515) (lf 123154966347792) (lf 128657491853515) (lf 128657491853515)) (node (lf 139103322218701) (lf 136352864600104) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 1769632) (lf 16712130743) (lf 91263491948552) (lf 1769632)) (node (lf 16107700368) (lf 3490065) (lf 115454224498748) (lf 16107700368)) (node (lf 100949364644900102929465358) (lf 85767544471580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153045214564909216) (lf 1117024657037197352) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1564833) (lf 8389615707) (lf 93462246801420) (lf 1564833)) (node (lf 68723570860061) (lf 3162439) (lf 68723570860061) (lf 68723570860061)) (node (lf 1761367) (lf 1135030261869674524) (lf 1761367) (lf 1761367)) (node (lf 16577781927) (lf 123159127375916) (lf 16577781927) (lf 16577781927))) (node (node (lf 1843361) (lf 1056887) (lf 7248412684) (lf 1843361)) (node (lf 21744091212) (lf 3187075) (lf 21744091212) (lf 21744091212)) (node (lf 104576584825608357357895706) (lf 1080963973643681832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 15772246187) (lf 123158725656640) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 44531361882121) (lf 2023667) (lf 1135030265225117774) (lf 44531361882121)) (node (lf 59926403964941) (lf 17249018097) (lf 1044928579018129450) (lf 59926403964941)) (node (lf 7315497035) (lf 1008918476381323280) (lf 7315497035) (lf 7315497035)) (node (lf 1135030266232520860) (lf 123159127375912) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 33537050976269) (lf 9150697582724241866934) (lf 5369167880) (lf 33537050976269)) (node (lf 35737953558569) (lf 3522845) (lf 127550597431356) (lf 35737953558569)) (node (lf 1071978770998018190) (lf 1008908581581832220) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990891) (lf 123157516566572) (lf 1990891) (lf 1990891))) (node (node (lf 1237135) (lf 16980599003) (lf 120952453529612) (lf 1237135)) (node (lf 68723570745373) (lf 3391835) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076798002144061571222) (lf 13422133288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13282160193960349040680) (lf 131956428636204) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 352291) (lf 2105583) (lf 4026990612) (lf 352291)) (node (lf 127007486189767) (lf 3506557) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224371956933029609626) (lf 1135009369000722472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 110016824868412175078228012) (lf 9150503900445091135552) (lf 110016824868412175078228012) (lf 110016824868412175078228012))))))
set_option maxRecDepth 524288 in
private def p9700 : Prog := (q (q (ReplayFast.packedGroup 6 0x119425c8041090906a600682c68347089c0d1413781d602da028c05101e501be03781b0812704dc165809282eb095c0ba828d035209b215cc48102aa12c20cfc179033d0aae0a28400854305141cf4209838607240f640e184120382142c1d100560222111c07505cd07de0fb809682a7088c0bc8152846f08dc05d427f85460be2139c12b02a509ae0aa848282470494091420f837607920dbc2370179048e0948127024611e20c9c25303cd005600a80f682bf05ac0af4047808e09aa0c8c25f032209ca098c03d04ca032202fc27f04fa017a087c10f0261060603b81b681ff03fc107813e80bb01740c04131832604c2113c03d059100161558004844b0a940b04009801203da0e3c1c7080d08860c880ec843f06ec0f3412b844e089414540fd8442087c145405f81fa04ac02f813e81df01ac077408180d6020211ec06701be003411e41e1850a09ec10e412183c20482100c07702de0a8410041d983b2021a0e5c1cb05710c0e1818359067e0ffa1acc0bf018a0fb219fc0c307cd047e19f811f018603141f2411f87d602fc1fd411d823e049408e4245848a0494097845c848b12bc0938462825b04b4091845c823b049c08e846e80e7091403940c181820dca01dc03b00720dea19fc381072e03041b7433788620234215431d86ba0da4060835886070e741c180c106e10bee17d844b011a10e217dc0910116125214bc43d091a023c2534247848e0a5a177c38706ea03041d940cf878e0cdc06783c285af031406183bc81f300940aa80f883ab075404342c1824a001a15cc22f03cd077e0ef83b6855b12b4247808f087d0a5e1a283f301a60f22016c031006600b40b941d388ee12f404d84a281030a540e9808084ef0a5c0404247848e0cfc0668338848f036406783c4848b014c02f802283a70bbc1234103828a106a02dc05b019103860e98102800f0714003405b80b602f2034c06901ba0384177824484db0bec135424b83960792122c28d0489091e1258277048d065e068825904d5056606e833880f701ec0cb402980520562128c4d5020d08f601d804704d9077e1c480c106ed01f60e4807d0582077a003c00704a203da0ffc35d06d603441ad40d5871603541bc41ed855a03da0dac1c503fd0396072823c82eb06140ba400b813e002a0b4c07702d101fe14e82f88017002c0f6807e82ff072c0e6828a821b063c08682b9036a014402a817f050a0b5a17ec06f01e501f60e48003011e01f211ec29904790ab615681de850f0a1c10e42c780d20b1a177c2c505e90aee0df8230804f0b5415d802685c706f40f342b384460542004c2d50566002216fc0bf07dd071e2048145063901860308057006103ee1118230800b071c00280fa85bb073c08042d9856e0462167c077032f0a6c0cb40ed80f603b215ec327028a107215bc211003204fa027c067056e0af4027426d84ae09b215cc10d04f609fc0bf805d05ad011e15c8046802b005415a82d4855b0ab416742d182da00da0cbc19703690b1e0778047057a0b1a0cdc29b03350b2e16e82d884b709f4141827282d305a412d417780be00c2010c17700410b261328180857f00ac05e42b9857e0c0201ac0550069013e027804684f30a940d5425d8416087212ac1d1010d04de1018136842b01dc0da4199821a04f2038c071033206d20d6c26d04f208520cdc19b00e206d20bac03b04ae05340ba403580be00d20d5c16d00ee08020d3c021042a05de15c82ee82c3082410e412b81fa0582094c12b04a9013612e804c81db06b416840e181c203b2078c09f0251024e0d3817681030384078407f80fe024a03ec07d010104de0d58136858b0b2c16442b985960ae215ec2e305790ade17182b6856b0b1415a42b3858a0aca16ec2fd05bd06a618182dc82eb069c0ba4159835205621aac0e509a106de0d681b68363038c1aa41af850a13020afc1b102bd02ae07480aa828306cc0a0413b836604ea09cc1b3027104fe0d9813e8177039c05d40c781ca031a0b0c1b102c102e607380b8817b039c05e40f381c603ca0c0c1af030105fe0d7817e836b06b40da402f81ce00ba16dc2e305b513560ec810289a7074404442bf85960afa039c0730061134613080c6899f07440f344cd840e08140e042f781ce00ac05c40f9804e0bdc07c44cb88ce055422744c983ee0702064c0e501911316028805b0061130613f827288db01b4018404d853201321aac29d01e50be6071807501e5032e07280ca836f0a940db42e187c20c9c006835482bf00b40af42d385c20b4a17bc2d505770b1415d42f183b20222174c0e3055201ec07942d1855206d2076c29101d90ac60e280f68253002c0944037855206b403d81b6806700cc029803684a30944167425b805a00d2090c25d04b6070208fc2b10242047c23b42b1898204bc236404f809e00820bbc03b02ed04f60d98019027904ae095812d08ed0956239812f09890136102828a8097012c028804c84a30be4158424f800a002211ec261051504a6094801f002907fe07b81ff05a20bc4174401d8146007410980b2805f08f401780bc849b0934128828a840306b40db41fd849e095414541b9840206e40fe42e583ee0452160c2e5058104f6108813c85cf00ac01842d7836604f2155c2ab05ad0b9617b82e485870bdc16142ad855a0b9a077c0e101dd) (q (ReplayFast.packedGroup 6 0x38e12d81af027202a407a406180c2038a072c06101c904ae030812a825b018411d40fd80c204ea07ac06102b9027e03080fc813b018407a404d80c20132045c2e3046101f6039812c803f01cc0e34015845a0702003c2b703ee01f2001c2b704a900062198003090e0714227812f01ee0b5415a8485003e0054078800108fa0b04028808b08f5000e243800300a20272001c47b011611ec0018487089e027c003408b811611fa049c187012502860ad82b2813f007c242409d813e0274050844c821301cc084413b84a608ea093c12f024d04ce097817a808b011425b412d84fe02da084c3d5062e05141eb407d827201f409d40bd817a07fa081c29f04b902fe02c8181018a02fa003c12f000d039e0f484cf003502ce03980b281cb09c4137822f01ea0792071c27104de03f40de40db8672036c19d82790669036e06d821301c301cc05b40db86720b4419a40c9858a0322066c06700b503062248091098d02f606680db06fd02ee11a81d2807f11dc245803f097902ae08381d90035016e147805a8153038c0f7407d83e201f2018c0e70061016e0a3805a8133033419e4041808208aa04bc07f016d01f60548096801f019c0a4800f034d0116222801f08cd010e09e81d900f901060208043008a114203ec1d5027101d610681030642050c192401b803609fc08c801b04a600ca004c0030011006e024801a80c702f4060405582e600ca016c055023d006e00d806303ea0a64016825c80c701fc00dc01b01e60a9401680b0803703cc00d8063005a069411b812301760c0a00dc02d00360196152803581e602c200dc02d006a006c11b80bb05de018a00dc075054e02bc0b0801b072500d601682370176018c17d809501e600d4050808c80c703cc0168073042607d403e8063013204b40324063805a01cc109811b047a018a04cc02d047a069203ec02d01e607d411e80f303ea00b4051821300fa095c0ac406d84920d7a032c3610212038202bc07705cd01560f680ba805b00b413c81e7039a087c02a821b042a05a410c806100ca054408a82e903ea015c04c804901ca068a032c11104210156016821b042a063c13c81690266087c02a82dd05b1015617481f4805b0154032802c80af04440554055843203cc032821b00e601540fa80ab00ae01b40cb81e7039e03d409f81b702520c0a036c057043e01540fa80ab00da09140f381cf01ea026409f826104ca04a40e381a102821062032c2f700c2086410d81e3006605ac07981f5022202ac03280fd0381049e09384c302aa122a0bdc12508e205542284119853e02c603980b0821305ec196800d06150386070846080c7018c187810901c2007c104843481c3038422941098882007c23040e1839206c4230407d894e070c03e4063855a12b4104848e803708741028119047201cc07081090036018a12bc297011e0936050809480fb129c21e807d0919038610e80e1020d02fe05f839a829f09ac259408f8886124404784b4825704ac0a7423b81fa08c20c0c23b07f902fe150830e806b02fc18e4023806a00dc0c08023016d0926184800d065508fe0fa823d854a097204fc47d089e027c24340f380ea0a9c079421185ba04fa0dec0f5038105ee0098011060900661088019015502560bd83370122022c22a4051814a06f40fa8051012906f6052808482f71184216808f08a5026e04d81bd08c505de0fc828f019504a609a813302f605da091c1230251040e0a4810284770aac18d420788520ca40a3841e816302c412e80b682bb057408b41ef853a081a0aec1ef02b908ae25c8473007e12220dbc2b7036d029e0dd81bf014d083618f8413028e10520b3c34f03ba0d4202ec20d00b9017e0b3805e83eb01cc05841a981b206a20bac18502e901f6047807c836f046c0db40bd817a0fa406184048233046409940c1874a03041c24065837e07d4115806482b305641e44121805611b2074c12100c203a2103c25f00c905660ac83e2811b0234223808b09250236048808d086d02fe16b83cb017e0f020bfc06102fd042e14f821d040a081c08540d382e20f4203cc3f101a60d0a011c079004504b609684ab024e117a11cc2810512087211bc27d050d06f622b809d08b505f60de8230823304640be8134846b08d4050809d08b108d6232809f0939026e11a80a10136126a11ac4a9013e125a115c1cd047d089e0f682be83fb0a4c1244151825605420f9c067061d067e0d2819f026507b611d8239038105760f980648213041c0ae8108836f0b9408e41b382e208fa0d8c1c303d9065e05d8237039a079a0bbc1f30231050625584a504d212ba088c05502ed0176088826300ba0502053c4c9026500560938014806300c4053417f806207f2095c031025503f601880fc81eb00c40bf40e580620392026c031009903a6018824c80cb00c4145406380620192023c03904b2011a013c02701e9016615e84168063018c02c8030802b007c00a40bd818a0b7a02dc017040607e40d34053842206cc0748272805308d4014405180a2016c05e827b00a506261518053036d042e11581c08197062411e404f801e013a024c06d098a0122053c0cb00ca029c043405f80be06aa064c291019103be148819680a7014c07940d185320872035c06b04ed032606880ee8127042c0494051850609f402880c88083) (ReplayFast.packedGroup 6 0xde0b78036809b010c0fc80008087000c1748410803f01fc00140018002007a01ec001007900ae000802a805b0004016403f8002013201dc001084500e60008352806b0004212402f800200e200dc00107e900460008426801700042144005800202ca001c0e1000300540008299006900060018075002a08fc0018005000204d40cf8015046e057c00a800300b2017a002c00300d2041c0908060800700141e8800b0036021405780510006004404d400b8006001401780548007002c05780030035002e08c8219006605fc00581290001002e14f801502c10016000820100ca0b3c045400383120212000c0330006006c02c816b09aa000408340038006006c021800b05d20a9402b84d30161000e00d800500b200ec00182f100ae0f42001c03f0006001201fc005044a016401d83d0800b00ec0028053079a00fc0a283ce80a700ec0028279021100ee01d8063022a00cc00081bb0036021c0578005021608f4029809a8077016400d803b044607d415b8083005e0402031c1f7014a006a030c2f10035017e128801a80bb01f411484cd01d20342023c0d7008d00ee178803a80b3016411b811101fe006c15f808880b30364019405380e602fa027c07300d901360398206809701cc0f9404580e60c9a020c073061100fe0398314807301cc192402780e60c3a012c0730651007e00f82e90819007e02f83f8801312fc25d84a7003e127c0288447024a0714249808d0011007e0e284bb024a111c07b82d5056a03c4234400b803e001607981f5002a082c0688103015e0014005824501f6049c15d822700c5002e00a8039000a082c06881e1015e028c07b82cd0586006c028802700161264063849d004a02f2013c0150036014410580d103c202bc25780c7097a030405e4005802a11d40e1803308a210bc01380f908e20acc050815708d60014127401181c2004401f81f5047a0fda01fc03f081e00fc0628392807f015c08f4027804e11d201dc2b7010900e60e281c3002a131a018c171001d009e22e8091085d009625080910875001e0828006802b00040194013840601aa000c013004a00540f18001037e00e2000c0150002004c05380ce8003004c0008025809e04d2000c013026a094c10c821b025a0054009807303c600e4087804d013e04bc090835502d604ac03f827904ce07ac08d81830002026c01883d8800300ec0298079008a000401280268077091c265803b07920d14006831a80770b84062832f052a0d94187803b035100c60da814e802b004c12980610269004e009825303d2004c0c981d10035004e082816d0096004c018803f034a0674137827102f2017404e8014807f012c01f8253057605f401c804e807f041400982b700de07d2009c0130063047402040138062012c027807302da01041298013048a02bc05f40318096054c172811300b2012c027804104a602ec06d803f00260914057813300610166025804f03c6094c0ca807a8097048c020c041020a094c0b6805900e6012c05f82b701b202d2025c04b00e605b4040807100810166039816d0102012c020805900e301c403ac0af002501c614e810501c601d202cc16d00960104082825300b203ac125820f00ea0734038405982c6076c06c807700b10206020825302c6076c02780d902da01cc0798059017e01da025c2530096078c03dc2bb007101de18f8081030101c615b80b5027202a408b406b8526085a020c06b0082013c10982190436006c07e805104ce02ec0dc82eb05a60ac2035c03f009201aa034c01b050a11b201ec421007a100c02fc073026d00f6168840a8073086c04c4031878e0f6c0628362805700ac1988023076100ae1d8802b06fa00e403d800f074601cc188805f07120a5401883ad030a06a41b3403180be0e24015837d00e60c441d180310772062c07780c9060100c614d819080570ec404b83b900e20e9c03d800f04660e8c0b2807700be0e2403480dd03be05d401582bf01720eb414181d7007a00c203dc201076101c60b483b080bf00dc0b6839480a70c8c18c80c50619013e072804b84a605f4075402d87be01cc1e982d1016d00760c6804e8027006c12a80aa8023087c267802c801f0e5c1b483b301aa0aa400e836d015e0edc0568313001e0eec008839d00e20ccc07681770275004600780d5003a0db405780ad06260edc0a4836900220eec0fc8476801f0ecc06a82210766035403d839d003a0db405783b7015a0c4c0a4819b06d207ec1998013074a0aa41d7800f0742014c02f80f508e1003e0a48203002e024c13a800e803b012c1d9801d04f20eda09dc18f075d035606a80e081eb05341d440d5876609e41cb404b80e60c4a020c04b0081033e0f181c08133086407a4041808201aa03cc0cf013201e205ec0bd01aa07fa097c16b036501ae097813f069604ec0a3813b04820cb40b3834f027a04fc1a5823303fa0bd41628141027a01ac0a1414782ca0d2209ec13d02830d040a0834c827b04f409d414380e60c1a0a0c2a903560d1a09dc13b06a104fe0b4834c827b0314196413b84020d32097c34d04f20d1a04bc073012d03d604f81c080c3087c171823103960182075c25303c9001600282ae804703ac07080f5047e006c011816f02da133a07ac2a505f903ae15482fc81b30414001801a813303ac06780d90131))) (q (q (ReplayFast.packedGroup 3 0x107c0078012800f015400c8007003e0022009c03f0026107a011c16d00fe0ed200ec1f9000a009c006801d02ee016c1cd83ab03320e7a010c16d00920cbc0248039002e01fc1ab401783f20054028400f802e0082000c00f0482039c000401f80aa09340284001800601fc000400f8046000c01b801f009a039c028800e8047103c02e801500030134028839300820004021828f009a008c027832b01960e4400e810d0719014602a82fb011d013e027805080af0ba4001405580aa000c03f817d0576089c044405584fe000a029c22300050146195802b071e0e640668040803b0524147818d01be007417682ff0359) (ReplayFast.packedGroup 2 0x1c0b88010800f001c00b8005004205b4004800d00aa005404a4009808a0174012400780620016010816d000a001c015804b0039001e002828d0042037c0b6816b002e00f401d802f031605d40068067008e00d4098801a800b05b4002807f0015001601181dd004205b4002807f004a00340338007007e)) (q (ReplayFast.packedGroup 1 0xca001c0150066000c03f836502c600b41f1828f01a60f841e881dd02d60f641ee823304860bcc16d8053077e030c014814b05710016001816d000a) (ReplayFast.packedGroup 0 0x15c0018001000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9700 : (runProg 5 (evenMask 217) (s9700,get4 s9700 0) p9700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h48 h76 h82 h84 h86 h88 h104 h106 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have good : Claims4 f s9700 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2779,(R Z5728 u48 48),(R u1 Z8 1)⟩,⟨Z940,(R u127 Z3252 127),(R (R Z7115 u74 74) u92 92),Z940⟩,⟨(R (R Z1815 u67 67) u97 97),Z3879,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2347,(R (R Z5258 u36 36) u84 84),Z2347,Z2347⟩⟩,⟨⟨(R Z377 u24 24),(R u122 (R u113 Z2943 113) 122),(R (R Z5847 u48 48) u106 106),(R Z377 u24 24)⟩,⟨Z1096,(R u127 Z3296 127),(R Z7471 u104 104),Z1096⟩,⟨(R u34 Z1931 34),(R Z4879 u48 48),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2398,(R Z5290 u84 84),Z2398,Z2398⟩⟩,⟨⟨Z689,Z3071,(R (R Z6826 u68 68) u92 92),Z689⟩,⟨Z1401,Z3498,(R (R Z7801 u104 104) u118 118),Z1401⟩,⟨Z2029,Z5139,Z2029,Z2029⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z5350 u86 86),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R u79 Z752 79),(R u127 Z3154 127),(R (R Z6979 u70 70) u92 92),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3756,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2240,(R (R Z5199 u84 84) u86 86),Z2240,Z2240⟩,⟨Z2678,(R (R Z5413 u48 48) u86 86),Z2678,Z2678⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),(R u127 Z2840 127),(R (R Z5764 u36 36) u48 48),(R (R (R Z165 u2 2) u12 12) u36 36)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u127 Z3261 127),(R (R Z7154 u74 74) u104 104),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R Z4774 u36 36) u84 84),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2358,(R Z5265 u84 84),Z2358,Z2358⟩⟩,⟨⟨(R u15 Z531 15),(R u122 Z2992 122),(R Z5870 u48 48),(R u15 Z531 15)⟩,⟨Z1171,(R u127 Z3300 127),(R (R (R Z7641 u92 92) u94 94) u118 118),Z1171⟩,⟨Z1940,(R Z4900 u48 48),Z1940,Z1940⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z3096,(R (R (R Z6867 u68 68) u104 104) u118 118),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R (R Z1496 u89 89) u94 94),Z3619,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2046,(R Z5158 u106 106),Z2046,Z2046⟩,⟨(R u49 Z2598 49),(R (R Z5369 u48 48) u86 86),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z761 15),Z3197,(R (R Z6989 u70 70) u94 94),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3813,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u76 Z2275 76),(R (R Z5206 u84 84) u86 86),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z2699 u84 84) u114 114),(R Z5601 u106 106),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨Z263,(R u127 Z2852 127),(R (R Z5785 u36 36) u48 48),Z263⟩,⟨Z990,(R u63 Z3268 63),(R (R Z7341 u92 92) u118 118),Z990⟩,⟨Z1911,(R Z4781 u84 84),Z1911,Z1911⟩,⟨Z2377,(R (R Z5272 u36 36) u84 84),Z2377,Z2377⟩⟩,⟨⟨(R (R u76 (R (R Z612 u68 68) u74 74) 76) u92 92),(R u122 (R (R Z3012 u106 106) u114 114) 122),(R (R Z6728 u68 68) u70 70),(R (R u76 (R (R Z612 u68 68) u74 74) 76) u92 92)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z3352,(R Z7675 u92 92),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5070 u84 84),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5307 u48 48) u84 84),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R u122 Z3108 122),(R (R (R Z6894 u70 70) u74 74) u104 104),(R u79 Z742 79)⟩,⟨Z1504,Z3635,Z1504,Z1504⟩,⟨(R (R (R Z2133 u73 73) u97 97) u106 106),Z5163,(R (R (R Z2133 u73 73) u97 97) u106 106),(R (R (R Z2133 u73 73) u97 97) u106 106)⟩,⟨(R u113 Z2624 113),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z788 79),(R u122 Z3215 122),(R (R Z7016 u70 70) u104 104),(R u79 Z788 79)⟩,⟨(R Z1631 u24 24),Z3854,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u76 Z2288 76),(R Z5238 u84 84),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u113 Z2739 113),(R Z5656 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R u88 Z2892 88),(R Z5813 u48 48),(R u79 Z346 79)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u127 Z3292 127),(R (R Z7427 u92 92) u104 104),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z4852 u106 106),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2389,(R (R Z5276 u36 36) u84 84),Z2389,Z2389⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z3057 127),(R (R Z6777 u68 68) u118 118),(R u15 Z621 15)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3399,(R (R Z7714 u94 94) u104 104),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2024 u104 104),(R (R Z5084 u48 48) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2510 49),(R Z5311 u84 84),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z746 79),(R u63 Z3128 63),(R (R Z6939 u70 70) u104 104),(R u79 Z746 79)⟩,⟨Z1514,Z3682,Z1514,Z1514⟩,⟨Z2212,(R (R Z5195 u84 84) u86 86),Z2212,Z2212⟩,⟨(R u113 Z2636 113),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z793 79),(R u63 Z3238 63),(R (R Z7032 u70 70) u118 118),(R u79 Z793 79)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),Z3868,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36)⟩,⟨Z2326,(R Z5247 u84 84),Z2326,Z2326⟩,⟨Z2768,(R Z5714 u36 36),Z2768,Z2768⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u63 Z2814 63),(R Z5735 u106 106),(R u1 Z91 1)⟩,⟨Z961,(R u127 Z3253 127),(R (R (R Z7116 u74 74) u92 92) u118 118),Z961⟩,⟨(R (R Z1817 u67 67) u97 97),Z3881,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2348,(R Z5259 u84 84),Z2348,Z2348⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R u122 (R u113 Z2946 113) 122),(R Z5857 u48 48),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1129,(R u127 Z3297 127),(R (R Z7472 u104 104) u118 118),Z1129⟩,⟨(R u34 Z1935 34),(R Z4887 u106 106),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R Z2399 u106 106),(R (R Z5295 u84 84) u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩⟩,⟨⟨Z690,(R Z3092 u58 58),(R (R (R Z6827 u68 68) u92 92) u118 118),Z690⟩,⟨Z1403,Z3517,(R (R Z7821 u104 104) u118 118),Z1403⟩,⟨Z2033,(R Z5141 u106 106),Z2033,Z2033⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u79 Z753 79),(R u127 Z3164 127),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3763,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2242,(R (R (R Z5201 u84 84) u86 86) u106 106),Z2242,Z2242⟩,⟨Z2679,(R (R Z5414 u48 48) u86 86),Z2679,Z2679⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u127 Z2841 127),(R (R Z5771 u36 36) u106 106),(R u1 Z200 1)⟩,⟨Z978,(R u127 Z3263 127),(R (R (R Z7156 u74 74) u104 104) u118 118),Z978⟩,⟨Z1873,(R Z4775 u84 84),Z1873,Z1873⟩,⟨Z2367,(R Z5267 u84 84),Z2367,Z2367⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u122 (R u90 Z2995 90) 122),(R (R Z6715 u68 68) u70 70),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1181,Z3318,(R (R Z7669 u92 92) u104 104),Z1181⟩,⟨(R u34 Z1941 34),(R (R Z5063 u36 36) u84 84),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5303 u48 48) u84 84),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z3097 u58 58),(R (R Z6881 u68 68) u118 118),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R Z1497 u94 94),Z3620,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2083,Z5159,Z2083,Z2083⟩,⟨(R u113 Z2621 113),(R Z5371 u86 86),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z766 15),(R Z3200 u58 58),(R (R Z7002 u70 70) u104 104),(R u15 Z766 15)⟩,⟨Z1606,Z3816,Z1606,Z1606⟩,⟨(R u76 Z2277 76),(R (R Z5207 u84 84) u86 86),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2700,(R Z5615 u36 36),Z2700,Z2700⟩⟩⟩,⟨⟨⟨Z267,Z2859,(R Z5792 u48 48),Z267⟩,⟨Z1046,(R u63 Z3269 63),(R Z7350 u94 94),Z1046⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z4782 u84 84),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2382,(R (R (R Z5273 u36 36) u48 48) u84 84),Z2382,Z2382⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u92 92),(R u63 Z3024 63),(R (R (R Z6737 u68 68) u74 74) u94 94),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u92 92)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z3359,(R (R Z7676 u92 92) u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z5071 u84 84),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5308 u48 48) u84 84),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R u122 Z3111 122),(R (R Z6920 u70 70) u92 92),(R u79 Z743 79)⟩,⟨Z1508,Z3639,Z1508,Z1508⟩,⟨(R (R (R Z2134 u73 73) u97 97) u106 106),(R Z5187 u48 48),(R (R (R Z2134 u73 73) u97 97) u106 106),(R (R (R Z2134 u73 73) u97 97) u106 106)⟩,⟨(R u113 Z2632 113),(R (R Z5379 u36 36) u86 86),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z3227 u94 94) u118 118),(R (R Z7018 u70 70) u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3863,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2289 u106 106),(R (R Z5240 u84 84) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u113 Z2743 113),(R Z5659 u48 48),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u88 Z2903 88),(R Z5832 u48 48),(R (R Z349 u67 67) u69 69)⟩,⟨Z1084,(R u127 Z3293 127),(R (R Z7432 u92 92) u118 118),Z1084⟩,⟨Z1924,(R Z4855 u48 48),Z1924,Z1924⟩,⟨Z2390,(R (R Z5281 u48 48) u84 84),Z2390,Z2390⟩⟩,⟨⟨(R u15 Z622 15),(R u127 Z3062 127),(R (R Z6786 u68 68) u104 104),(R u15 Z622 15)⟩,⟨(R (R Z1389 u89 89) u92 92),Z3420,(R (R Z7715 u94 94) u104 104),(R (R Z1389 u89 89) u92 92)⟩,⟨(R Z2025 u104 104),(R Z5085 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2530 113),(R Z5312 u84 84),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z747 79),(R u127 Z3151 127),(R (R (R Z6971 u70 70) u92 92) u94 94),(R u79 Z747 79)⟩,⟨Z1515,Z3722,Z1515,Z1515⟩,⟨Z2217,(R (R Z5196 u84 84) u86 86),Z2217,Z2217⟩,⟨Z2647,(R (R Z5401 u86 86) u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z794 79),(R u127 Z3248 127),(R (R Z7057 u74 74) u94 94),(R u79 Z794 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z3873,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2329,(R Z5253 u84 84),Z2329,Z2329⟩,⟨Z2769,(R Z5715 u36 36),Z2769,Z2769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u127 Z2834 127),(R Z5736 u106 106),(R u1 Z92 1)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R u127 Z3254 127),(R (R (R Z7121 u74 74) u94 94) u104 104),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1852,(R Z4751 u84 84),Z1852,Z1852⟩,⟨Z2355,(R (R Z5261 u84 84) u106 106),Z2355,Z2355⟩⟩,⟨⟨(R u1 Z415 1),(R u113 Z2952 113),(R Z5863 u48 48),(R u1 Z415 1)⟩,⟨(R u88 Z1156 88),(R u127 Z3298 127),(R (R (R Z7636 u92 92) u94 94) u104 104),(R u88 Z1156 88)⟩,⟨(R u34 Z1936 34),(R Z4898 u48 48),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2400 u106 106),(R (R Z5296 u84 84) u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩⟩,⟨⟨Z691,(R Z3094 u58 58),(R (R Z6833 u68 68) u94 94),Z691⟩,⟨Z1412,Z3613,(R (R Z7828 u104 104) u118 118),Z1412⟩,⟨Z2034,(R Z5144 u48 48),Z2034,Z2034⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z5359 u48 48) u86 86),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u79 Z757 79),(R u127 Z3166 127),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3793,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2245,(R (R (R Z5204 u48 48) u84 84) u86 86),Z2245,Z2245⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z5598 u36 36),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨Z261,(R u127 Z2846 127),(R (R Z5783 u36 36) u48 48),Z261⟩,⟨Z979,(R u63 Z3265 63),(R (R Z7332 u92 92) u94 94),Z979⟩,⟨Z1899,(R (R Z4777 u84 84) u106 106),Z1899,Z1899⟩,⟨Z2368,(R (R Z5268 u36 36) u84 84),Z2368,Z2368⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u122 (R u90 Z2998 90) 122),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1216 88),Z3320,(R (R Z7670 u92 92) u104 104),(R u88 Z1216 88)⟩,⟨(R u34 Z1942 34),(R Z5064 u84 84),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5304 u84 84),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R u122 Z3099 122),(R (R Z6886 u70 70) u74 74),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1502,Z3632,Z1502,Z1502⟩,⟨Z2084,(R Z5161 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2622 113),(R (R Z5373 u36 36) u86 86),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z3201,(R (R Z7009 u70 70) u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1629,Z3831,Z1629,Z1629⟩,⟨(R u76 Z2286 76),(R Z5220 u84 84),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u49 Z2707 49),Z5623,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z2883 u24 24),(R Z5811 u48 48),(R Z270 u2 2)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u63 Z3271 63),(R Z7395 u118 118),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z4789 u36 36) u86 86),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2384,(R (R Z5274 u36 36) u84 84),Z2384,Z2384⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R u63 Z3037 63),(R (R Z6767 u68 68) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z3380,(R (R Z7685 u92 92) u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R Z5078 u36 36) u86 86),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R Z2504 u104 104),(R (R Z5309 u48 48) u84 84),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u79 Z744 79),Z3114,(R Z6929 u70 70),(R u79 Z744 79)⟩,⟨Z1509,Z3641,Z1509,Z1509⟩,⟨(R u34 Z2145 34),(R Z5188 u48 48),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2633 113),(R (R Z5386 u48 48) u86 86),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R u63 Z3232 63),(R (R Z7019 u70 70) u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36),Z3864,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36)⟩,⟨Z2318,(R (R Z5243 u48 48) u84 84),Z2318,Z2318⟩,⟨(R u113 Z2744 113),(R Z5702 u48 48),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩⟩,⟨⟨⟨Z353,(R (R Z2906 u104 104) u118 118),(R Z5833 u48 48),Z353⟩,⟨Z1085,(R u127 Z3294 127),(R (R Z7437 u94 94) u104 104),Z1085⟩,⟨(R u34 Z1925 34),(R (R Z4864 u36 36) u48 48),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2396 u106 106),(R Z5283 u84 84),(R Z2396 u106 106),(R Z2396 u106 106)⟩⟩,⟨⟨(R u79 Z660 79),(R u127 Z3063 127),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u79 Z660 79)⟩,⟨(R (R Z1390 u89 89) u92 92),Z3456,(R (R (R Z7716 u94 94) u104 104) u118 118),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2027 u104 104),(R Z5131 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2531 113),(R Z5341 u86 86),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z748 79),(R u127 Z3152 127),(R (R (R Z6975 u70 70) u92 92) u104 104),(R u79 Z748 79)⟩,⟨Z1516,Z3733,Z1516,Z1516⟩,⟨Z2224,(R (R Z5197 u84 84) u86 86),Z2224,Z2224⟩,⟨Z2665,(R (R Z5404 u48 48) u86 86),Z2665,Z2665⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3249 127),(R (R Z7071 u74 74) u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,Z3875,Z1796,Z1796⟩,⟨Z2330,(R Z5255 u84 84),Z2330,Z2330⟩,⟨Z2777,(R Z5721 u48 48),Z2777,Z2777⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),(R u127 Z2837 127),(R (R Z5757 u36 36) u48 48),(R (R Z164 u2 2) u36 36)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u127 Z3257 127),(R (R (R Z7126 u74 74) u94 94) u118 118),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z4759,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2357,(R (R Z5264 u48 48) u84 84),Z2357,Z2357⟩⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R u113 Z2955 113),(R Z5869 u48 48),(R (R (R Z483 u2 2) u12 12) u26 26)⟩,⟨Z1167,(R u127 Z3299 127),(R (R Z7640 u92 92) u94 94),Z1167⟩,⟨(R u34 Z1937 34),(R Z4899 u48 48),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z695,(R Z3095 u58 58),(R (R Z6836 u68 68) u94 94),Z695⟩,⟨(R (R Z1495 u89 89) u94 94),Z3618,(R (R Z7830 u104 104) u118 118),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2040,(R Z5148 u36 36),Z2040,Z2040⟩,⟨(R u49 Z2597 49),(R (R Z5366 u86 86) u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z760 15),Z3177,(R (R Z6986 u70 70) u94 94),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3794,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2273,(R (R Z5205 u84 84) u86 86),Z2273,Z2273⟩,⟨(R (R Z2697 u84 84) u114 114),Z5599,(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨Z262,(R u127 Z2849 127),(R (R Z5784 u36 36) u48 48),Z262⟩,⟨Z980,(R u63 Z3266 63),(R (R Z7336 u92 92) u104 104),Z980⟩,⟨Z1905,(R (R Z4780 u48 48) u84 84),Z1905,Z1905⟩,⟨Z2376,(R (R Z5269 u36 36) u84 84),Z2376,Z2376⟩⟩,⟨⟨(R u79 Z557 79),(R u122 (R u90 Z3004 90) 122),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u79 Z557 79)⟩,⟨(R u88 Z1217 88),Z3351,(R (R (R Z7671 u92 92) u104 104) u118 118),(R u88 Z1217 88)⟩,⟨(R u34 Z1943 34),(R (R Z5069 u48 48) u84 84),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5305 u84 84),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z3105,(R (R (R Z6890 u70 70) u74 74) u94 94),(R u15 Z732 15)⟩,⟨Z1503,Z3633,Z1503,Z1503⟩,⟨(R (R Z2130 u97 97) u106 106),Z5162,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2623 113),(R (R Z5374 u36 36) u86 86),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z787 79),(R u122 Z3209 122),(R (R Z7014 u70 70) u118 118),(R u79 Z787 79)⟩,⟨(R Z1630 u24 24),Z3832,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u76 Z2287 76),(R (R Z5237 u36 36) u84 84),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u113 Z2738 113),(R Z5636 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z2884 u24 24),(R Z5812 u48 48),(R u15 Z309 15)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u63 Z3273 63),(R (R Z7423 u92 92) u94 94),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z4795 u48 48) u86 86),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2388,(R (R Z5275 u36 36) u84 84),Z2388,Z2388⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u92 92),(R u127 Z3051 127),(R (R Z6768 u68 68) u94 94),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u92 92)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z3397,(R (R Z7712 u94 94) u104 104),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2001,(R (R Z5081 u86 86) u106 106),Z2001,Z2001⟩,⟨(R Z2505 u104 104),(R Z5310 u84 84),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u79 Z745 79),(R u63 Z3127 63),(R (R Z6934 u70 70) u92 92),(R u79 Z745 79)⟩,⟨Z1510,Z3642,Z1510,Z1510⟩,⟨Z2189,(R Z5189 u48 48),Z2189,Z2189⟩,⟨(R u113 Z2635 113),(R (R Z5393 u48 48) u86 86),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R u63 Z3233 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36),Z3866,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36)⟩,⟨Z2319,(R Z5244 u84 84),Z2319,Z2319⟩,⟨(R u113 Z2745 113),(R (R Z5713 u36 36) u48 48),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩⟩,⟨⟨⟨Z366,(R u122 (R u113 Z2940 113) 122),(R Z5834 u48 48),Z366⟩,⟨Z1086,(R u127 Z3295 127),(R Z7441 u94 94),Z1086⟩,⟨(R u34 Z1930 34),(R Z4872 u48 48),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2397 u106 106),(R (R Z5288 u48 48) u84 84),(R Z2397 u106 106),(R Z2397 u106 106)⟩⟩,⟨⟨Z688,Z3068,(R (R (R Z6822 u68 68) u92 92) u104 104),Z688⟩,⟨Z1399,Z3458,(R (R Z7730 u94 94) u118 118),Z1399⟩,⟨(R Z2028 u104 104),(R Z5134 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2534 113),(R (R Z5348 u48 48) u86 86),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z751 79),(R u127 Z3153 127),(R (R Z6978 u70 70) u92 92),(R u79 Z751 79)⟩,⟨Z1520,Z3735,Z1520,Z1520⟩,⟨Z2238,(R (R (R Z5198 u36 36) u84 84) u86 86),Z2238,Z2238⟩,⟨(R Z2670 u36 36),(R (R Z5412 u48 48) u86 86),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3250 127),(R (R (R Z7107 u74 74) u92 92) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,Z3878,Z1797,Z1797⟩,⟨Z2345,(R Z5257 u84 84),Z2345,Z2345⟩,⟨Z2778,Z5723,Z2778,Z2778⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9700 ok9700)
