import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s29650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 7748569368537659473990) (lf 57349)) (node (lf 270351) (lf 7822203192758487072784) (lf 270351) (lf 270351)) (node (lf 131405666967751) (lf 8043600166933097791534) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 7231871349203642138632) (lf 16040943823) (lf 16040943823))) (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 6862963498122637312024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443416787) (lf 12483035194) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982748884) (lf 8560090967907697573900) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849072136) (lf 85768349704220) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825623061) (lf 8855211860285916020764) (lf 3825623061) (lf 3825623061)) (node (lf 12839366271999406669852) (lf 9298239993616737894484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599005) (lf 9002947938064399990804) (lf 16980599005) (lf 16980599005))) (node (node (lf 1253401) (lf 1080977173353726030) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 134148203995184) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 1044943972181000240) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3293521) (lf 9003002014245277368400) (lf 1597587)) (node (lf 1237135) (lf 8043618164838932889616) (lf 1237135) (lf 1237135)) (node (lf 53331750412305) (lf 119858445107246) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 8560090965708674318344) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 9150368770466037219352) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248672278) (lf 786504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 8560181039900245147660) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 1116999921515298860) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 7600878299267658596380) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 74773166424072) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 9002893904764476096550) (lf 1007711) (lf 1007711))) (node (node (lf 10268876937) (lf 131954482479200) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276495052932) (lf 9297978762848117375020) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803303) (lf 1098986069003329604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 9002902918560800620594) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1135002771931267118) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 8707754990291166740488) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 981891930814890000) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841409253391) (lf 83569326751768) (lf 25841409253391) (lf 25841409253391)) (node (lf 14363033752) (lf 136353267253326) (lf 14363033752) (lf 14363033752)) (node (lf 136905641238713) (lf 8560054943508725055508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677893637) (lf 954870335600754742) (lf 1677893637) (lf 1677893637)) (node (lf 16711622839) (lf 85768350007324) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 936825694683004940) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8117396148228301717546) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 9150269686876188377104) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 1135001672419442732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 990907373118521426) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 8560181064089500958776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 9298275985030361579536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8929188018558074372242) (lf 136351656640566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131109) (lf 8559955859918876213260) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706439) (lf 107212585041944) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660497452) (lf 9298140881439586730008) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 120410684874907) (lf 16912449632) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 8560117993903508357140) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848893111279748) (lf 1597512) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1532061) (lf 8855392004271011168284) (lf 1532061) (lf 1532061)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1062947375842476080) (lf 3285391) (lf 3285391))) (node (node (lf 10537361549) (lf 6715389541134645952528) (lf 10537361549) (lf 10537361549)) (node (lf 12175328513094792527882) (lf 9298113870836938735660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057823917) (lf 8117197971152999383048) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 9002902928456405270596) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 9002947965552190685254) (lf 548869)) (node (lf 778267) (lf 9297942718657935556624) (lf 778267) (lf 778267)) (node (lf 113813078204559) (lf 9297978763947629002798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 6789167505832317108232) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (node (lf 129204361732267) (lf 7895981166252251250712) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 927843784262795322) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059465) (lf 1135014318951071772) (lf 114908697059465) (lf 114908697059465)) (node (lf 169328549183508) (lf 783712101901647900) (lf 169328549183508) (lf 169328549183508)) (node (lf 12839492374438441811996) (lf 1135024762163822678) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050845) (lf 8707908119275567382548) (lf 17249050845) (lf 17249050845))) (node (node (lf 84626873552489231146975240) (lf 116561319559252) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1614019) (lf 9150368781461153497132) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1098976173398679602) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 990906273405468720) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 9003002015344788996178) (lf 1409359877)) (node (lf 2214830097) (lf 9297996761853464100880) (lf 2214830097) (lf 2214830097)) (node (lf 62127843385361) (lf 138550143057966) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 7305739390291907379208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652990688889487364) (lf 878287698908119056) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417387) (lf 819738701508034584) (lf 1417387) (lf 1417387)) (node (lf 14430134423) (lf 1117005965339246664) (lf 14430134423) (lf 14430134423)) (node (lf 113643749955258445950943288) (lf 8707800028486463782924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 954858784151683107) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277846) (lf 819740900531290140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827031) (lf 936823495659749384) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 9003056034351061729318) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6789122479188201341064) (lf 1135039060579942512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 43435608825863) (lf 7896044227642150830124) (lf 43435608825863) (lf 43435608825863)) (node (lf 16712016101) (lf 1044943972181205062) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 9002947954557074407474) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 1876101) (lf 9298113855443775946768) (lf 1876101) (lf 1876101)) (node (lf 102158438002440724053245970) (lf 102266795671606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 8560226073697495678984) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 113259898847256) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 131955623329876) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 936830091722620948) (lf 16712016057) (lf 16712016057))) (node (node (lf 86321931657363) (lf 1080971125167358006) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1062926485121916940) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7305793452179133595690) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 119858310889516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 1044956066809110620) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 8117504242315940200504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 6862891440528599253016) (lf 12416508041) (lf 12416508041)) (node (lf 51132995625029) (lf 8855392018564662329398) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 6789167508031340363788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 1116999920173121560) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959873587) (lf 9150666008041444212760) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 954876377143345230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 7748515297854340235284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 131954482479176) (lf 3691175955) (lf 3691175955)) (node (lf 16980074653) (lf 981870487116922908) (lf 16980074653) (lf 16980074653)) (node (lf 15638241477) (lf 882798991828877354) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 936849882931986480) (lf 3178761) (lf 3178761))) (node (node (lf 10805813397) (lf 7600833256674315042832) (lf 10805813397) (lf 10805813397)) (node (lf 120410416439435) (lf 9150566939844758159404) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152620) (lf 6124985639985762959368) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3178821) (lf 8707800059272789360708) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 9003002008747719229510) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 8043600150440423374864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297806) (lf 8855274920576303972398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 8707628889501600137224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 9150359763266782461976) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832803989) (lf 1080966172667281466) (lf 14832803989) (lf 14832803989)) (node (lf 16712130775) (lf 8707691942095406694412) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817673) (lf 13087637548) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 8043564128240474112028) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 1135026961187078234) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980484317) (lf 891803990382477350) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428900450345598984) (lf 117660831187030) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1062950674377728056) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 1062970465587003440) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 9003074085033454960744) (lf 4630683653)) (node (lf 6509830161) (lf 1116971880478736400) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 9298086850338686091310) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9445818464107210014928) (lf 7305793433487435923464) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218155) (lf 7600896311467144855576) (lf 15906218155) (lf 15906218155)) (node (lf 135804116164807) (lf 136347495694408) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125199416) (lf 8707908114877520871436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 107214061436974) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 102265050841116) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 1062924286098661384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 936842186350526506) (lf 2105567) (lf 2105567))) (node (node (lf 6107127819) (lf 6420151563962208682000) (lf 6107127819) (lf 6107127819)) (node (lf 98530627489893313900199942) (lf 9150422824656682041388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 945866978798223434) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 9003074055346641010738) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 8855419019271705673744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 133605092925651) (lf 927841584031531062) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 8707908112678497615880) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 878301993096364056) (lf 5301985295) (lf 5301985295)) (node (lf 130853629149350) (lf 131951596797976) (lf 130853629149350) (lf 130853629149350)) (node (lf 67626072629275) (lf 14362083414) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1098959680723877908) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525703317) (lf 13087752250) (lf 117108525703317) (lf 117108525703317)) (node (lf 11585104751532957843482) (lf 136349911810076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 8707746001783609655338) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 7600761199080276983824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729796874309) (lf 138550008840236) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623630630956) (lf 5460866824533992112136) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408183) (lf 9002956965054864048184) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1908921) (lf 7895909108658213191704) (lf 1908921) (lf 1908921)) (node (lf 46734814781461) (lf 1116992771199860790) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 891789696731316236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175837705) (lf 878296495806578716) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 6715389547731715719196) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 1117005965339394126) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 7674737328758622568468) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282175639) (lf 14631329882) (lf 12282175639) (lf 12282175639)) (node (lf 138550948757660) (lf 1116978477548699676) (lf 138550948757660) (lf 138550948757660)) (node (lf 1941733) (lf 108858027065392) (lf 1941733) (lf 1941733)) (node (lf 3326217) (lf 1098979471933243440) (lf 3326217) (lf 3326217))) (node (node (lf 14832378013) (lf 774698307187736592) (lf 14832378013) (lf 14832378013)) (node (lf 44535523139655) (lf 1135001672419639340) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 8560280149878373056580) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 9003074068540780544074) (lf 1204359)) (node (lf 1826977) (lf 9297978747454954586128) (lf 1826977) (lf 1826977)) (node (lf 53331750412361) (lf 95663954657326) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084153393) (lf 891787497708060680) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 783709902878392344) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 134705007206549) (lf 9298239979323086733370) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233928) (lf 94564442800163) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855654) (lf 9297942725255005323292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135028616763703452) (lf 1135043453861691488) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 7231952430489609371686) (lf 1056879) (lf 1056879))) (node (node (lf 10268893321) (lf 119859854442586) (lf 10268893321) (lf 10268893321)) (node (lf 11953940565910645915652) (lf 8043600165833586163756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642313) (lf 945863680263340100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 8707691962986127622194) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 10805780625) (lf 119856431841296) (lf 10805780625) (lf 10805780625)) (node (lf 131955422773392) (lf 981880382721572910) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731804368) (lf 8707745983091911983112) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 9150422813661565763608) (lf 15906218125) (lf 15906218125)) (node (lf 14430150809) (lf 1135043453861691464) (lf 14430150809) (lf 14430150809)) (node (lf 136905775456441) (lf 9002758786880050085908) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 9297996768450533867548) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 76972189679628) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8560090984400371990570) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 981879282807144492) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1098989367538212938) (lf 7181262891) (lf 7181262891)) (node (lf 3440941) (lf 8560172056890246201400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 1116971880478933008) (lf 11745419399) (lf 11745419399)) (node (lf 133605361377491) (lf 1135007169977581622) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 666609713886167052) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 927848735823216664) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688749) (lf 8855364980474223640600) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733439131) (lf 136354072559706) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 9002812830075578630164) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822122132367603810436) (lf 981891933633462330) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550758555) (lf 927827291588378652) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 945837291984273428) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8707854088174666743850) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875768844) (lf 8855139796094808195088) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12101532530700077023240) (lf 7896161321232462676012) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429788193594314358828) (lf 6567671468958578475016) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522871) (lf 9003074058645175894072) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 9150287705672744402968) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 12482838586) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1062926485121531916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44533509398537) (lf 13087506460) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390700723) (lf 7600833263271384809500) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555767837) (lf 981901273442500692) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 7748569341049868779540) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 16913031292) (lf 12282159239) (lf 12282159239)) (node (lf 1515681) (lf 9298275991627431346204) (lf 1515681) (lf 1515681)) (node (lf 1892455) (lf 115455096930352) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044942872669356080) (lf 3293453) (lf 3293453))) (node (node (lf 14832345229) (lf 6715398548333900709904) (lf 14832345229) (lf 14832345229)) (node (lf 100949364644900102929432590) (lf 819750794525327406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 9003056050843736145988) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8117504250012521594950) (lf 90117)) (node (lf 778273) (lf 8043564121643404345360) (lf 778273) (lf 778273)) (node (lf 114912858267791) (lf 819750796135940142) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 8707610875103090622472) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 774702703623634968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295916693) (lf 131953878499386) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 8707664920497642422284) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849055752) (lf 85768349966364) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7852204083) (lf 9150359765465805717532) (lf 7852204083) (lf 7852204083)) (node (lf 105181121531399715726983196) (lf 981902372954128470) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719069) (lf 8117513229723985657876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 1117005970372755534) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 828760194346844210) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 936859778536783920) (lf 3457297) (lf 3457297)))) (node (node (node (lf 873778601320824964) (lf 3162451) (lf 8707908152260916215888) (lf 873778601320824964)) (node (lf 999887088542466190) (lf 837748701971038224) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 62127843434513) (lf 11677728814) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 8707664918298619166728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 9297942723055982067736) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 16107044936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122665) (lf 8707754992490189996044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 878301994572759086) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 7822239228152575868956) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8707755006783841157158) (lf 974959) (lf 974959))) (node (node (lf 12416393365) (lf 136352529055840) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 837764093523214380) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 909835982755938374) (lf 16175145191) (lf 16175145191)) (node (lf 3440927) (lf 8117477217419641045042) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 927820694518611984) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 9150666020136072118318) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 107212048171024) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049810471) (lf 1080947480969412632) (lf 61026049810471) (lf 61026049810471)) (node (lf 136353804877976) (lf 138552290541646) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114361) (lf 9002776801278559600660) (lf 16712114361) (lf 16712114361))) (node (node (lf 5704458261) (lf 963877534855512118) (lf 5704458261) (lf 5704458261)) (node (lf 1515673) (lf 1080949679992668188) (lf 1515673) (lf 1515673)) (node (lf 1925349) (lf 945832893937762316) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 8560118005998136262698) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 9297843639466133225488) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 113261241024556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 8707755016679445807160) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3195245) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515687) (lf 6346382606463792283672) (lf 1515687) (lf 1515687)) (node (lf 8929206032956583854226) (lf 138550679928886) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131093) (lf 9002677717688710758412) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892968591) (lf 1080947480969109528) (lf 13892968591) (lf 13892968591)) (node (lf 11216124826914795126800) (lf 1080947480969609240) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956933029675210) (lf 136355548954736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 8707691946493453205524) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 113262784528456) (lf 1237015) (lf 1237015)) (node (lf 2072763) (lf 8043744272225569259548) (lf 2072763) (lf 2072763)) (node (lf 7852564549) (lf 882796792805621798) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 6862963493724590800912) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328519691862294538) (lf 963864884700430380) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091565) (lf 8559919828922833928200) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 9002920942854914785348) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 8117513257211776352326) (lf 90119)) (node (lf 188431) (lf 819734301850910736) (lf 188431) (lf 188431)) (node (lf 131405532717199) (lf 837765193034842158) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 8043555118842196099096) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 8855392020763685584954) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 878297596391964716) (lf 88520417976457) (lf 88520417976457)) (node (lf 169332575764530) (lf 95667980976156) (lf 169332575764530) (lf 169332575764530)) (node (lf 139103053766869) (lf 9150666042126304673878) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 9003056024455457079316) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330320810210796666888) (lf 1080980471888609364) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630403) (lf 9297942734051098345516) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 882806688410271800) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 1044949469739221040) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 8707908153360427843666) (lf 4630585349)) (node (lf 6509830173) (lf 9664266256) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 7822347324439237607470) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 7674674271766769500168) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887652997286160605194) (lf 774698303698001936) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611234445) (lf 8855256894083166552088) (lf 11611234445) (lf 11611234445)) (node (lf 16577650887) (lf 117654187327560) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 9002947933666353479692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 954858784151855150) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685179542) (lf 8855256896282189807644) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 9003074048749571244070) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 8043618180232095678508) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 1062958370959122502) (lf 16712081641) (lf 16712081641)) (node (lf 3227943) (lf 9003001997752602951730) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 15302230148) (lf 963849491537641488) (lf 15302230148) (lf 15302230148)) (node (lf 102158438020455122562727954) (lf 837769592691966006) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 8707800026287440527368) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 878287699444989976) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 136353669906516) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 990873288056373268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108257235091) (lf 1116999922186387510) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834533905444192282) (lf 119857237147676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990887) (lf 1098955282677751820) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 7453367404769078444074) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237069837) (lf 6862891436130552741904) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729796874311) (lf 11543511084) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 8560226100085774745656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 702645109585575960) (lf 15637880999) (lf 15637880999)) (node (lf 64327672045651) (lf 963870382258569270) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 8560054939110678544396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175854093) (lf 1134990677302861848) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691405331) (lf 9298239960631389061144) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956382669815962) (lf 963883576398102606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 8117450179329202356244) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 13826023502) (lf 5838921751) (lf 5838921751)) (node (lf 1417373) (lf 8855419025868775440412) (lf 1417373) (lf 1417373)) (node (lf 1908965) (lf 936842187357421610) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 990893079265738800) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 7822194185559232315408) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053955576127045770) (lf 9298140892434703007788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399415980) (lf 6272559592575707807752) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195205) (lf 9002947964452679057476) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8707908146763358076998) (lf 1204357)) (node (lf 1319067) (lf 819734303461523472) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125265038) (lf 9150422825756193669166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 801715503818473480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 837765199746654346) (lf 9297933715856727310360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443416773) (lf 1116994970223116346) (lf 16443416773) (lf 16443416773)) (node (lf 16712130743) (lf 9002839847275296391180) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 927848737165393964) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 783712103512260636) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944788) (lf 9298239996915272777818) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872513900345131228) (lf 936839987327270950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345582600) (lf 1080981571400237142) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953868501719538221060) (lf 7600878308063751618604) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 891820484734795844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 1098999263142838320) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 10805813401) (lf 1134986279256653840) (lf 10805813401) (lf 10805813401)) (node (lf 132505178595473) (lf 954858784957300782) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837160) (lf 7674728314962298044424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95117487743115) (lf 878301992559493136) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417357) (lf 8043618169236979400728) (lf 1417357) (lf 1417357)) (node (lf 118211661586583) (lf 138546787385416) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 9003056020057410568204) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 7600896313666168111132) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095471648) (lf 1098953083654496264) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 990885382684278826) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 6715299469142098378768) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 9297996777246626889772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 990902975072010314) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 7305793459875714990136) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 9150566924451595370512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211795902611) (lf 100062001168438) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 9003056017858387312648) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 878304192119652376) (lf 9731956875) (lf 9731956875)) (node (lf 130853629149326) (lf 136349643374616) (lf 130853629149326) (lf 130853629149326)) (node (lf 104576584825608357357961242) (lf 138552827412566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108257235077) (lf 927848738104918074) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824107) (lf 138548935098396) (lf 12550824107) (lf 12550824107)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 9002893906963499352106) (lf 2105593) (lf 2105593))) (node (node (lf 10478164982626875818004) (lf 7822122127965194256400) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120437257) (lf 927836087681400876) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429734148749317144620) (lf 6124949611188743929864) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424567) (lf 8707854095871248138296) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277828) (lf 3482023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1908873) (lf 8043483061248158040088) (lf 1908873) (lf 1908873)) (node (lf 64327135158293) (lf 1135007169977778230) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 936825693676109836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 878297595318222876) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 6862963500321660567580) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 1135020364117311566) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429659287) (lf 1597536) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 1134992876326617116) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 111057050353712) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 891820483057057840) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 8855211853688846254096) (lf 10537312397) (lf 10537312397)) (node (lf 61028197556295) (lf 9150666019036560490540) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 7305577260705321746440) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 8707854102468317904964) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 8117513262709334491216) (lf 1597575)) (node (lf 1269911) (lf 837748700360425488) (lf 1269911) (lf 1269911)) (node (lf 62127843434569) (lf 1080959575597318190) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 936823494652854280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 95667712540696) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 13825065032) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155217544) (lf 94564442988588) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 6863008536317934354460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297895580) (lf 9298276037806919712880) (lf 138553297895580) (lf 138553297895580)) (node (lf 1056863) (lf 8707691956389057855526) (lf 1056863) (lf 1056863))) (node (node (lf 12416393367) (lf 1080983770423492698) (lf 12416393367) (lf 12416393367)) (node (lf 125358554259650) (lf 819749696624312364) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282196226605860044900) (lf 990899676537126980) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 9002839868166017318962) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 1319065) (lf 9664462864) (lf 1319065) (lf 1319065)) (node (lf 131955422773392) (lf 9298140893534214635566) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011597586640) (lf 9002893888271801679880) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6346382602072256233604) (lf 927848735286345744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 16711868569) (lf 119860592590926) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 765693303735009300) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677893651) (lf 107214598111286) (lf 1677893651) (lf 1677893651)) (node (lf 12416639129) (lf 10469572636) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 1153058960071049438) (lf 9002812842170206535722) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698127515) (lf 7822104113566684741648) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 94564443029548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 945870277333106768) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 8707746009480191049784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 15503581351) (lf 1134986279256850448) (lf 15503581351) (lf 15503581351)) (node (lf 120410953375891) (lf 119858981978166) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131123) (lf 6789068428839538032652) (lf 8121131123) (lf 8121131123))) (node (node (lf 11745222795) (lf 954870333587488792) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 9298086838244058185752) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139083) (lf 138553095848026) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 7231952420594004721684) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848893111279762) (lf 107214866743354) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845856939) (lf 8855364982673246896156) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707908131370195288106) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 9150287701274697891856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8043735273822407524396) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 6789032397843495747592) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907717) (lf 3309941) (lf 9731907717) (lf 9731907717)) (node (lf 32438747504683) (lf 9297861658262689251352) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 102261024423994) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 1098955282677366796) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907356971112272592904) (lf 954870333855924252) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133053122240658) (lf 7822194192156302082076) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 1117009263874277460) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 8117504222524730900500) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 14429642887) (lf 14429642887)) (node (lf 2105529) (lf 6715398563727063498796) (lf 2105529) (lf 2105529)) (node (lf 7047274567) (lf 120952655151152) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 1062957271447273520) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 6862972500923845558288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912858300615) (lf 100067235512366) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 8707529810309797806088) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 9003074065242245660740) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 8560226107782356140102) (lf 155653)) (node (lf 221207) (lf 783705506442493968) (lf 221207) (lf 221207)) (node (lf 131405666967695) (lf 8855256906177794457646) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 765686706665242632) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 102816082665643) (lf 94568200896536) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206611) (lf 136351925076026) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 9002812825677532119052) (lf 8121147507) (lf 8121147507))) (node (node (lf 79724190736521) (lf 107212853477404) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852154901) (lf 9297933718055750565916) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861148) (lf 1080981565830070358) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 9002956945263654748180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143619751945) (lf 1135020368882270286) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 783720899605282860) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 882803389875388466) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 990902974870536240) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3195219) (lf 9003056057440805912656) (lf 1089541)) (node (lf 1318945) (lf 8855274904083629555728) (lf 1318945) (lf 1318945)) (node (lf 62128917192777) (lf 131953073193006) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 9002812823478508863496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 24740957921293) (lf 107214597963811) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 6863008534118911098904) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134471) (lf 16643981384) (lf 14430134471) (lf 14430134471)) (node (lf 66528306077753) (lf 9002902897670079692812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 107214061240366) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 7896026204447548293148) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778319) (lf 891787499385962504) (lf 778319) (lf 778319)) (node (lf 974943) (lf 8707854085975643488294) (lf 974943) (lf 974943))) (node (node (lf 10805780617) (lf 138551552344160) (lf 10805780617) (lf 10805780617)) (node (lf 47834058006599) (lf 102266124582956) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 945864779774967878) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 9002920932959310135346) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 1417349) (lf 9150512881256066826256) (lf 1417349) (lf 1417349)) (node (lf 102158438020456222141603906) (lf 9298239972726016966702) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523460) (lf 1080971122617221136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 91277957943850287122169870) (lf 1116976278525247512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16644751512) (lf 119860995244116) (lf 16644751512) (lf 16644751512)) (node (lf 17249018089) (lf 801722100888240148) (lf 17249018089) (lf 17249018089))) (node (node (lf 5704491029) (lf 981891933365026870) (lf 5704491029) (lf 5704491029)) (node (lf 2039993) (lf 113260167282716) (lf 2039993) (lf 2039993)) (node (lf 1990885) (lf 990868890211549196) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 8707691958588081111082) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 6346382602065745772560) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 116559775957036) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787)) (node (lf 3309873) (lf 8560199078488010473528) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368201) (lf 6420169582758764707864) (lf 1368201) (lf 1368201)) (node (lf 8929206034056095482002) (lf 927841585239539766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 8560036924712169029644) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600842263877932630150) (lf 1080947480969371672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369155862660481040) (lf 1116976278525444120) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8191345281055680184474) (lf 138554572243056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 119859854393416) (lf 3691192343) (lf 3691192343)) (node (lf 12550774941) (lf 963856088607408156) (lf 12550774941) (lf 12550774941)) (node (lf 15906709733) (lf 990883183862710310) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 882806686598234160) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 774698305577123856) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385788735498) (lf 9150548925446248644652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 8707493781512778776584) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 8117504248913009967172) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 9002956972751445442630) (lf 77978150488493595035746308)) (node (lf 778263) (lf 100065222246416) (lf 778263) (lf 778263)) (node (lf 8781650092566125297862) (lf 102266258800686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 774702705234247704) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804037) (lf 963872581281824826) (lf 14832804037) (lf 14832804037)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697043081) (lf 878301994438541356) (lf 114908697043081) (lf 114908697043081)) (node (lf 1387172460663029780) (lf 7600842270470639566876) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733455517) (lf 1080983764853325914) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549869) (lf 9003074038853966594068) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428900450345598996) (lf 1117009268907638868) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 6863008545114027376684) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 990893079467360312) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 1062963868517138480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 8707908158857985982556) (lf 1409392645)) (node (lf 2214797329) (lf 79171280240656) (lf 2214797329) (lf 2214797329)) (node (lf 12396716473473078771784) (lf 8043708253324154880046) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 141303419347153) (lf 8560117987306438590472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887652997285959254020) (lf 774698305241579536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 9297978751853001097240) (lf 15906218155) (lf 15906218155)) (node (lf 14430036119) (lf 119853210615880) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 8560280119092047478796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9297978754052024352796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695248) (lf 990866691188293640) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105591) (lf 828755793683021866) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 837764095133827116) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 1098987168514957382) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 8707908135768241799218) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 9150548910053085855760) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 8855274924974350483510) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 878296495538143256) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971407) (lf 119856968712216) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978075) (lf 138552693194836) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056315) (lf 1044916484390125588) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 1135014320695902262) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909034) (lf 10469769244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892547) (lf 81370236190740) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 8117450191423830261802) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 702640711539064848) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 131952938975276) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1062977062656868447) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 8707800052675719594040) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 85772107743256) (lf 15637733513) (lf 15637733513)) (node (lf 51132995624981) (lf 981884780768084022) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 828739301008605196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854089) (lf 1134990677303123992) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840787) (lf 9298275989428408090648) (lf 3959840787) (lf 3959840787)) (node (lf 1810525) (lf 981897974907617358) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 8707745989688981749780) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 2072749) (lf 9298140883638609985564) (lf 2072749) (lf 2072749)) (node (lf 16443613413) (lf 1062942977796333610) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 1044936275599491120) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 7895981161854204739600) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173196812426) (lf 1080958476085887020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 666607514862911496) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227973) (lf 8117513256112264724548) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 9003056051943247773766) (lf 1597573)) (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 9297996778346138517550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186161) (lf 828737101985349640) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 6715398552731947221016) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295802005) (lf 1135009369001033786) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 7305793435686459179020) (lf 16577880279) (lf 16577880279))) (node (node (lf 7674566190327676371080) (lf 954870334929666092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 8855220867485170778140) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510666338460) (lf 1117024657037197408) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056891) (lf 990883183661023270) (lf 1056891) (lf 1056891))) (node (node (lf 84122774184073) (lf 1117010368419266646) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940559313576148996) (lf 7822239236948668891180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 1062977062656868400) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 16107839694) (lf 8855392014166615818286) (lf 16107839694) (lf 16107839694)) (node (lf 1085498367919587536) (lf 7748515291257270468616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86321394720901) (lf 878304191582781456) (lf 86321394720901) (lf 86321394720901)) (node (lf 1941677) (lf 837753100017549336) (lf 1941677) (lf 1941677)) (node (lf 9076798001593970114710) (lf 1117024657037197384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 9003074034455920082956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 837755299040804892) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 666609717040283660) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 1044928579018031146) (lf 2056431) (lf 2056431))) (node (node (lf 85232590957988797898440714) (lf 6862873421732043227152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821732469624815622) (lf 11543314476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 7674728341350577111096) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 9298140877041540218896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361361107) (lf 1080963973643829302) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 9003074032256896827400) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 107212584845336) (lf 9731956871) (lf 9731956871)) (node (lf 130853629116558) (lf 138548666662936) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439179) (lf 14630518874) (lf 121510733439179) (lf 121510733439179)) (node (lf 114248065300118170422165562) (lf 7305712375291212873748) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 117108525670533) (lf 954870335869190202) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824091) (lf 7822347314543632957468) (lf 12550824091) (lf 12550824091)) (node (lf 1089999768121016514) (lf 909808494965243924) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105585) (lf 8560181056392919564330) (lf 2105585) (lf 2105585))) (node (node (lf 10478164982626875817996) (lf 8043483056850111528976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259970569) (lf 9150512896649229615148) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314407980) (lf 6272523563778688778248) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473719) (lf 8707908139066776682552) (lf 3473719) (lf 3473719)))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880969) (lf 702645111196188696) (lf 15637880969) (lf 15637880969)) (node (lf 64327672045637) (lf 9150666024534118629430) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 990868890009862156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398541) (lf 878301993364799516) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 774704902646890524) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 9150666037728258162766) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 8560199058696801173524) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 114354578513968) (lf 2007269) (lf 2007269)) (node (lf 3195149) (lf 936856480001851440) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 9150359758868735950864) (lf 121506572181645) (lf 121506572181645)) (node (lf 43435743043599) (lf 9298239971626505338924) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 7453151213295266594824) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 9003002007648207601732) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 8560235120479169036368) (lf 1204363)) (node (lf 1269903) (lf 102264245534736) (lf 1269903) (lf 1269903)) (node (lf 44535523123217) (lf 1116988373153153070) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991999184976) (lf 1044909887320358920) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 783709904489005080) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 14227767368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 9002893890470824935436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 107213927219244) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 819740898920677404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 630578720997998600) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 8117450189224807006246) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 1117012567442522202) (lf 88520954912905) (lf 88520954912905)) (node (lf 116561454579844) (lf 8855256905078282829868) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040712) (lf 1044942872669577284) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490077) (lf 9002893911361545863218) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3195229) (lf 1155205) (lf 1155205)) (node (lf 1319057) (lf 131951059927056) (lf 1319057) (lf 1319057)) (node (lf 131955422773392) (lf 1080959575597514798) (lf 131955422773392) (lf 131955422773392)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 954870333050617872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189349415) (lf 10201137176) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711852185) (lf 13825212494) (lf 16711852185) (lf 16711852185)) (node (lf 141303956283577) (lf 6567806583544469602324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946361877) (lf 13087719478) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 927827290380369948) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 7231952432688632627242) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 684626314640162832) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 1080958476085690412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 990906273606893648) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 9002893914660080746552) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 13355901063) (lf 13355901063)) (node (lf 12282290311) (lf 9150666003643397701648) (lf 12282290311) (lf 12282290311)) (node (lf 133605092909203) (lf 12214599734) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 7231790286609372577804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 963877532842246168) (lf 13892706443) (lf 13892706443)) (node (lf 62125695672337) (lf 8855401009271242670104) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510733373595) (lf 16107044960) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 954846693886673028) (lf 1116999922454822970) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 9298086840443081441308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 1044916484390510612) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 9003056036550084984874) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 9297861653864642740240) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519692063694914) (lf 954857685445673004) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507057873069) (lf 7231754255613330292744) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 32438747488267) (lf 6420241640352802766872) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832804051) (lf 1080966172667084858) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004498644) (lf 6789203536828359393292) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82209907429028706310520840) (lf 963877533110681628) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133053390676114) (lf 8043555121041219354652) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718556701) (lf 1135023662652194900) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8560226080294565445652) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 981897981551394894) (lf 14429905047) (lf 14429905047)) (node (lf 2105505) (lf 783720897994670124) (lf 2105505) (lf 2105505)) (node (lf 7047274535) (lf 127550328922160) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1098986069003108400) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 783705504831881232) (lf 270363) (lf 270363)) (node (lf 131405666967755) (lf 7600878309163263246382) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 9002677715489687502856) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 7674755370644922777670) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 8707800060372300988486) (lf 286725)) (node (lf 221199) (lf 9150368766067990708240) (lf 221199) (lf 221199)) (node (lf 131405532717255) (lf 9150404811357684154414) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 6567806576947399835656) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 96218878664843) (lf 7600833261072361553944) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510330785941) (lf 138550948364346) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059469) (lf 1116999920441557020) (lf 114908697059469) (lf 114908697059469)) (node (lf 7852204053) (lf 6715398554930970476572) (lf 7852204053) (lf 7852204053)) (node (lf 12839492372788973043740) (lf 1117010363385905238) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050861) (lf 9003001981259928535060) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759285257) (lf 963886881576763476) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 8855220876281263800364) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 936846585403932722) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 945870276460675120) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3227987) (lf 9003074071839315427408) (lf 872488965)) (node (lf 2214830105) (lf 9150422809263519252496) (lf 2214830105) (lf 2214830105)) (node (lf 53331750363153) (lf 136351119769646) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074449) (lf 7231952413996934955016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 80999653353768227677749252) (lf 878285499884830736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351139264859291660) (lf 100065759117336) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16577650899) (lf 16912449608) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259515496) (lf 8117504218126684389388) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 13087653934) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685277862) (lf 8043600157037493141532) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827035) (lf 909801897895477256) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 8707908129171172032550) (lf 909407) (lf 909407))) (node (node (lf 12416393353) (lf 1117024662070427760) (lf 12416393353) (lf 12416393353)) (node (lf 56630151028807) (lf 7822257251347178405932) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175145189) (lf 990900776048754758) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 8707800049377184710706) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 1876141) (lf 9150539902853831098384) (lf 1876141) (lf 1876141)) (node (lf 102157552558725185994768402) (lf 9298276001523035996206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 9002920909869565952008) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1134990677303164952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16644735128) (lf 14227865684) (lf 16644735128) (lf 16644735128)) (node (lf 141303956185273) (lf 882786895388868628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 107214598307894) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 116558702215196) (lf 16711622809) (lf 16711622809)) (node (lf 1876163) (lf 1044912086343999500) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 9002839863767970807850) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 117659287601196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 1098993765584724050) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 8707773031077955321912) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209157) (lf 3260781) (lf 40133852209157) (lf 40133852209157)) (node (lf 1908903) (lf 6715317487938654404632) (lf 1908903) (lf 1908903)) (node (lf 1744981) (lf 8855364996966898057270) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 765688905688498188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 1080971123154092056) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1134990677303361560) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 138555109113976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 7674728321559367811092) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 13087014984) (lf 5838675991) (lf 5838675991)) (node (lf 16980074669) (lf 8855401011470265925660) (lf 16980074669) (lf 16980074669)) (node (lf 16443580645) (lf 1098969576328912934) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 891813885987192880) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 94567664025616) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314800843) (lf 981879283209945132) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167084) (lf 9002641686692668473352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 8707854103567829532742) (lf 1106053)) (node (lf 778255) (lf 7822239221555506102288) (lf 778255) (lf 778255)) (node (lf 8191291231262545068174) (lf 837765194645454894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186217) (lf 8560054936911655288840) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 3244411) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 8855211858086892765208) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 981886979791339578) (lf 16443482325) (lf 16443482325)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 114909770817677) (lf 107213927022636) (lf 114909770817677) (lf 114909770817677)) (node (lf 169332575764500) (lf 7822203199355556839452) (lf 169332575764500) (lf 169332575764500)) (node (lf 139103053766813) (lf 1117012562409160794) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 828753594659766310) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1728707) (lf 819749695013699628) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1044936275599810616) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 1098992666072973360) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 9003056064037875679324) (lf 4630618117)) (node (lf 6509830169) (lf 1080943082922901520) (lf 6509830169) (lf 6509830169)) (node (lf 12396644407632502259728) (lf 927837187193028654) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419314385) (lf 8707691939896383438856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9887652997286160605188) (lf 878296495001272336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 102264782405656) (lf 11611234445) (lf 11611234445)) (node (lf 16577650839) (lf 131948912312392) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259417144) (lf 9003001976861882023948) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 981891932828155950) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 837755297430192156) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600452128) (lf 1044909887320743944) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105583) (lf 882798990016774186) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 6346364587667236257808) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 8855274919476792344620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 936859779543466058) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 9003056040948131495986) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 981863890047156240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410953392339) (lf 12214403126) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 9003001974662858768392) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 878297595049787416) (lf 5301723143) (lf 5301723143)) (node (lf 96218677297294) (lf 10201333784) (lf 96218677297294) (lf 96218677297294)) (node (lf 50033349713947) (lf 119861129461846) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 1062930883168043028) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657349) (lf 107214866546746) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909018) (lf 131951865233436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 828743701672427540) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 8560172049193664806954) (lf 2105597) (lf 2105597))) (node (node (lf 10477894764999764770828) (lf 85771570872336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729259986953) (lf 136350985551916) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1099005860212703327) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 8707809059874974351416) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 3441009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515657) (lf 7600761203478323494936) (lf 1515657) (lf 1515657)) (node (lf 64327135158341) (lf 1080963973644025910) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 882782497342357516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143082815497) (lf 1135014318682636312) (lf 18143082815497) (lf 18143082815497)) (node (lf 7718002739) (lf 6420241642551826022428) (lf 7718002739) (lf 7718002739)) (node (lf 53332555817045) (lf 1080977167783559246) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 9002893894868871446548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (node (lf 2072733) (lf 1080949679992864796) (lf 2072733) (lf 2072733)) (node (lf 15906676933) (lf 107758515421232) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1062950674377408560) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682637) (lf 8043555114444149587984) (lf 121506840682637) (lf 121506840682637)) (node (lf 1695823) (lf 1116987273641721900) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366828) (lf 6567707497755597504520) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260741) (lf 9002956971651933814852) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 9003074066341757288518) (lf 1138823)) (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 1712209) (lf 11677532206) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 882780298319101960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 6862972505321892069400) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443416725) (lf 9150666026733141884986) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 8117450174931155845132) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 963877534184423468) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 9150368772665060474908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138553297944732) (lf 1135039055815114848) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 9002812839971183280166) (lf 1056887) (lf 1056887))) (node (node (lf 10268893333) (lf 1135024766928781398) (lf 10268893333) (lf 10268893333)) (node (lf 97926681115941660810297348) (lf 7896026213243641315372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 936856481008582724) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375389) (lf 1099008059235991600) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 1319069) (lf 116557896908816) (lf 1319069) (lf 1319069)) (node (lf 14027440272) (lf 9298113871936450363438) (lf 14027440272) (lf 14027440272)) (node (lf 1153054011731837136) (lf 8560172030501967134728) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 95117487743109) (lf 107212047974416) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 8855274908481676066840) (lf 15906218125) (lf 15906218125)) (node (lf 16711868629) (lf 1135039055815114824) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 8707610881700160389140) (lf 16712130793) (lf 16712130793))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 747674510333100044) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 7305712387385840779306) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 684626313029550096) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 927836086473392172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 1062960569982378058) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 7748515317645549535288) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 12282355879) (lf 1080943082923098128) (lf 12282355879) (lf 12282355879)) (node (lf 120410819158163) (lf 1116992771199664182) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 6124985642184786214924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 13087473688) (lf 11745239183) (lf 11745239183)) (node (lf 26941189365777) (lf 927825092565123096) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003542139091) (lf 131956025983066) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 8560090972305744085012) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 963877535123947578) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16845856947) (lf 7896134290838605381660) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 936830092729516052) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8707755008982864412714) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 702640713149677584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 9298086849239174463532) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590572) (lf 630578717843881992) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 9003056044246666379320) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907719) (lf 3539313) (lf 9731907719) (lf 9731907719)) (node (lf 127555698213000) (lf 8855139800492854706200) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995510293) (lf 9298239977124063477814) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 1044912086343614476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26940249612297) (lf 878304192388087836) (lf 26940249612297) (lf 26940249612297)) (node (lf 102266796662930) (lf 94568469331996) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725987057749) (lf 9298239990318203011150) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 9002920916466635718676) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642899) (lf 16644595832) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 114355585286192) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 990899676335603760) (lf 3244301) (lf 3244301))) (node (node (lf 14832345237) (lf 9297933711458680799248) (lf 14832345237) (lf 14832345237)) (node (lf 100949364644900102929465358) (lf 9298276000423524368428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 8707908145663846449220) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3260753) (lf 8560280156475442823248) (lf 1597579)) (node (lf 1826971) (lf 7822257235954015617040) (lf 1826971) (lf 1826971)) (node (lf 62128917192783) (lf 116559910174766) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 1062924286098276360) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8855220865286147522584) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 14630469704) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 8117459182130410602508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 1080971124496269356) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 8560172046994641551398) (lf 1007727) (lf 1007727))) (node (node (lf 10805780629) (lf 1135026965952036954) (lf 10805780629) (lf 10805780629)) (node (lf 125357547602052) (lf 9150404810258172526636) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757368004680) (lf 1062957271447494724) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522845) (lf 8117459203021131530290) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 136349106503696) (lf 319523) (lf 319523)) (node (lf 16107839632) (lf 1116988373153349678) (lf 16107839632) (lf 16107839632)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 963877532305375248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 981868287690866712) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644751572) (lf 131955220676686) (lf 16644751572) (lf 16644751572)) (node (lf 16712114409) (lf 6789167512429386874900) (lf 16712114409) (lf 16712114409))) (node (node (lf 46731190542357) (lf 927848737836482614) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 954848888547246108) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 909804096918732812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 7305739408983605051434) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 8855121781696298680336) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 1116987273641525292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 1062963868517261392) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 7674737348549831868472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 15503646887) (lf 9298239956233342550032) (lf 15503646887) (lf 15503646887)) (node (lf 8043744303020015894674) (lf 131953610063926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 7305577262904345001996) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 981891931351760920) (lf 11745222791) (lf 11745222791)) (node (lf 1369121227842879504) (lf 981868288093667352) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 138003407855819) (lf 16643981408) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 1135014320964337722) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532077) (lf 954848889352650780) (lf 1532077) (lf 1532077)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 936846584397054000) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230805) (lf 6420241635954756255760) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 9150539918246993887276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091621) (lf 7305541231908302716936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 8707755023276515573828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267570048622626) (lf 6715389545532692463640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14295916741) (lf 113262180548666) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 7231925394598193938444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907429036952849072140) (lf 981891931620196380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 774704904257503260) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12839492374438441861204) (lf 9150666041026793046100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599021) (lf 8707800032884510294036) (lf 16980599021) (lf 16980599021))) (node (node (lf 7896026202252887867526) (lf 113262784675918) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181376672) (lf 95669054717996) (lf 17181376672) (lf 17181376672)) (node (lf 7986798631) (lf 129749620613168) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 936857579513495600) (lf 3408145) (lf 3408145))) (node (node (lf 270359) (lf 95667175669776) (lf 270359) (lf 270359)) (node (lf 114912858300559) (lf 7822239238048180518958) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 747672308155727880) (lf 16175194287) (lf 16175194287)) (node (lf 3490121) (lf 9002920943954426413126) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p29650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211444e87db060a0d3a1a5c37306950d3e1b9834e86a30dcc1a844a18a461282251c52309450fe629283f887bf0e141ef43e3870a0f8a1eec38507b9112e1c3844aa2a7147c298452d8a3e14b2297c51f0a5d0e861c483a082c3149c0b05123871e448a86ec23121b9438611e90e0a1770e3485d508f8702423a84cc055213142ce1b990b2a17f0e3485f50a58706429285cc5272171454601f9050a0af15a482b504b8a1e412a3d7c5770f5d41860219060882b14ac20a44e38a4e138a1cec38907390e6e1c4839a881f14ac207440d8a561032209c52b082511961c7846488bf0e3c22f43c187160f0225ac52909690a1e06d828687870e2c1e143bf87160efa1ddc38b07750ef61c583bc87d70e341f543ed871a0fb2231c38f08c513ae29384ea89cf149c27344e58a4e1392274c52709d144e61c59138901700fc405449b8086126a8a7c51f0a62211c44a879906e606b484481d5018e453604f8112a29706348a4c8490f1b22143c651478bfe0b4a8a2c031072d450e24b867aa283152c33c4833909e20ca3e9c8850fa544fe2ff8632a27b12440ad513b8bb6177c2aa513980be16441e1513781be036c011439787020e5a230c38f08c13fb606b9078907306b40e9483788e63fb2416c1c301a6088a0d9c7470a4606cc22188371072227444a8845105a14c40ff84a0a26b1d1c27c912d04561e7e42881d309a71f9c3cf41b383661b4c22184d2a26708e40d445358a3e14d21d0c039074144c62fd85f90aa944be4248883910a220a896c51f045613e4298512b9e0e3fd42389028a2531cb4399871288c3195409a8460a24f0e342e58554a24b084c10d81a88f6f1f943db51238256118a2c5c58f0b161cea890c38f02561182857c74d215d447e1c78460a23b217c3b7c8430edd446e1c58587077d41967f08fe307e23faa3ddd0650f75446606482c6a22f172c04e8298a22b1cfc32f86f2a22708d405c8116a22315d4125459f8aba167a887c2d1221b181c301855487270e041c9510b84820214141510994562cec0528bb4833b0a8c0ce5107866244161998ad2a2070f542ae8396a203098c1948260a1ff43fc70a80f31cd943fe07a80f91bb543f60208156a1f3191c325835ca0bb0e142dc905d21f143ee01790f4a1f309040458282a1ef0acc87850f58ac20e620cec5610b6a0e041208085005e0a0c0ce83988fe3210c3f850f38aea19e2878c03d049543be36184970346056c876c36f0cf543ae2b6870d0cf143a638790e7891e19ea3c3c7f30fca1e1a872c14503a5438e2fa837705b6032416250e181ae045a86fc5f50b9e187a86ec51f0e9210ac29950db870215841ca46c781e628ea35cc6b90d8e1cea86cc08b0501435e5e585cf19c1435611c80d90229434e8698fe90ac6409a869c55f0ac23faa18dc37506351dae3b587eaa1a300ac1ca50cf8716016407183c2a19b14a40bd8023036e088a865c42b083e28d2864c89d0f75074628f853303a2431e42390c5912a1e62861c6d90dae1552860c23d01ae0462062c5c30c1503060608011018942fe04983eaa17b1d4c19e837e823708f408d44118a56038c20850bb81260fb285cc6df08aa139a426c84f109942de11e8118a16b00ec8318022a1671b4c0d9834ea1631b94857c5f90e7542b632a813505f542ae06b90a9847a044a853c6450aaa1a3c33e50a58b02013c1da476b911a1daa851c5ff0c6d1b7636e873aa14307e4061509f8dde175a84ec7590fd1426e38885eaa133151c2a083bea12f16cc2e9509586b2088a849c7ed10cb21f443247b183da042c05d419d833a1ec2848c69d02fa0ca2401c803033b222c3f44195833a0654111508f8ac600c423d8398a11b18a4311873aa117194c37382fca11308ac10885310f42227442250879006222c3b950858322420e35790818f22213c443507f892e056a83ec5fd0c6d41ee10b821505aa1cdc19550798bfe0b5283bc37502ca1a2418e86af20eb1f3c44e887e82c31b6c273415b82c2004c0ad5073812202ea837c5ad0c771adc2ecc6c50e7517561c6906e8a6f176429b85d48c6b18d4397863aa0e316cc2eb506f8b9602741f5506d8aaa182c323873aa0c7049c09282228f53418c3d444118c121042835c52b0c121052834c17b0445419e29584108f5f15ac2ba8ff88ecf1d9c3d747fb90861fea832c89d10d91fd644588028eb31d643fa4007800e00042be8252a0c7222c42c449b8712126a7a5c88b0f61216e0b98222905316d42d98f4a8ec31d844144009801200042bd83b28eb71d6c42d453b8b3e14ec33347f78eb61fda830c389092a0e721cfc3890aee0e7a82fc80710fa209a82ec3e10eca1ed282dc5d71006222c43050598ad615dc2b88ff6893715cc24d480b871215a41cf449b89360e823b2c7651015415e24a905587120e82829c88b0f5141461c4839ea09f04ac241815e8f07212c2f7c8730f0505ee0bb817b004517ae2f785430bd505d60bc8175004541360b7816d0045412e36d81bb09cd412631b85650c71411e09482fa8d0301dc03d8022850f1cbc14382d28cf71a042a2867aa08b186c30b8fd4a08704a432582faa083156c3528666a07f006c2a68260a07b152c1798260a06f40dc81c903b994210ac5155039884a106c65e503799ba28f42138ca2a06b1cc402bc05700b6088a819c03b02bd) (ReplayFast.packedGroup 6 0x1b3c27886f4a45f18240718412a3df05ac8f7522d8b820a5a915cce3084a3292910ca3f19be10ac671509f8c9619f23cdc16b0d1608443eb831a8297052c0a9802285df0bbc176875f0ec2112a076c51f02ce427c29a40eb835a0dcc11480ed039e03ac07887950f1a0622076c79b0f2e1e343b180ed0311482e90581bf05ed227e44f922119c548a62b68678a44f012c12a51f18c1247c2912c0690321482e856920b05f1488e2e48298a4431bac66f842b24420dac2f58bcf0b9e10fc7c6522185ba0dac5e7489f913e28fa90fc1d3040a0622907c13d044e074a44fcce30dd6483c1af80c10bd6227c16e8bcea43b1b3c37a489f96a2227c5e7521b85b6187a90cc2db162d483e9078ce2a42f1e443eb48999132076290ac13d24270ba48f1c6d1035a0d3c8f181d2a423337c27d8b50a41f337c2158c850e821e645a8520d8e861e62905c65309cd422e399908b065148261fb9207902a212a902c2e92165480e27b822f23fd47ee0b591faa40304a417b51ffa2a647f686c86f2a3f7148c1b9868b05d247e618d87298fb21ca286fc74321bd47de12c82d4a3eb44dc16a51f3871e0e3427251f181c60b528f7c68b0635472621391c8a3db00640ab5155a2aa073a3c2c7410452173c0528784a327464c40951eb837e088a8f4c21d20cd479e19c837f0e5a1cbc8e851e589a607528f1c79d0fc147860c9918901f5477e3c68794a3bb068c0ad51db8aba0e523ccc4fb0f3147661b987db0ec60d3c0b191d785ce0ca28eac21d09d11d961fc83f70af61d941f151d387460f628e8c25705aa0884195511981c644628e7c395239b02a48e5c77b0fe54726198918ea38f1d6c3f551c580c209342ca8276a387027414b51c1806a41dc01151bfa1b2454a8dec21d023146ee02e84ad0b1a0f028dcc5430a9e19f28dbc543052d46b614591aca36b00dc8d9c571049546c641591af908a14d28d6c2f1004546ae0db81b90d01433605a90cca35306dc0dc8022a34f093413b51a582ca0642190c32105f5468e29a9149032546863bd8868a33f1a5439d519d8bee0fda327c64f0e75466e020824a8ecb1d943d1519989f61d0c1d7485b8a52216a8cbc7550c7146560a781490045464e41784a2a32301a4080518f846201a48c6c535229206423bec0a50ef9462e16782d50c060a628c4c78d0f01438e86288470a5d1df616e80c904f603fc87190c90ef9461e03f823922ee461611081a8a30705d4195518181a20fe2436c4fb10d945fe37384eaa1bb08ec1a1837e90db08ac21582dd014a4374436884b040e17bc07f517d8bc2155205bc0b70166008a8bdc4eb09d2113c28d5179874a1a2c0b584a2a2ef01fc8bac239022545ce2a282faa2e300ec05e42f58dc206f417a835c91331e6c3c6818c89a7134c44c516f82c6088a8b6c0d7222545ae0b8832aa2c70a5c1ae50dfa1be0eba8a7c1bb09d1222e2c883c090db08ac8b14351a29e187a162c6d1111617d413d886d21921f6c1a882c4a2d3213429a516781ae0b4a8b2c1cd1d99458e86e9161a18e07528afc0d7228d45760d681d4a2b7024c06151598db613a28abc5f3074a0fe28aad0c50f15453e43a853486a3081c1a84875909a21d288cc60905a5440e2b4839aa1eb1d843f750df8dea43664358846a1a343743c18100a15f1e9c422509f8ec62112844c23706fd41de0288053044521de11d837e8f0b03fc30f878510ed41762fe84129f2b032c0804f358e8613ec8a948a39bae387c1518e04914339dc7ca82a31e69227e2e780a51cf122762ff82d091371f6c1a74895826a195417e4893882e027c08d488f8456453a446c51f211114ee2ad853a83671a1c0d941d184560742298c7470a61222e3a090de910b157c84f487d866a41da416c527105921e601591028db31b64857487381164172427c3772231210e1c090f4902f0e0486847e78b7243623d8c7550c6d14ce01987b0858b0ddc162427f848209fa141c24105050a06120828087cb0e141f243af8a3e14ca1c1c383075d0ed61c183b4863b0dd418e4255847e0952128c23f04a1094e11f8252849f08fc12742c786ee0b1a1f0c38507c10c661ba8318862f0dd418b434d86e60d321cac38107290e661c0839888930e1c22443b187060ec21d9c38307650ede1c183b6888b0e1c222444d870e1132223c387088d0fde29283f68f431f9c3d047e38fce1f8a3ecc7e70fb11e4e3f387928f0b1f9c3c24211909e08423cec84f0f391ffe42788168fcb213c3ff4791909e1e423bdc7e50ef51dc63f28770801b210c0064821908620823bcc8430ef121c64398870902b21cc40a47cb910a1f2a417c885105d21ae44a88928fbb22543ee47c9912a1f223d3c89d0f4d1d8e44e876290572274415480f913a203a3edc89d0fb51f3e44e87ce90af21ac43c484190d6210236ac87d0da906d643e81b4907f21f441f481d90fa2072403c87d100d1f0e43e87c28eef21f43bb481b911a206a3e0c88d0f811e9644587a48eaf222c3ab48239116208a394c8a30e51215644f872890a7228439447a791361ca236ac88f0da914fe42a853e8f4b214c29f47a390ae14fa108c7a504211e863d382108f2b1e8c10847638f4208420dac795036900363b1800c8ebf1d7c006475d8eba00323abc75700191e66115851f0a66211c44a8799035a074c44986d10de6)) (q (ReplayFast.packedGroup 6 0xf5c7ed4e3f9c7e3f9a7eec3d31fb9402680483c7078a4092804d01507a240229d0c57d04a53f761ea83c9200938fe1eb83cd1fb938f671f8e49078e38f271fc3d1078a38fa9cfc64f05f914ae29580d904454e761c585912185237646e8554a73720fc413539985d20c329cbc2b70c694e563008554a727032c21185f307f14e460488298a71f1cbc39a871280eb08e4416807523d7149c8f543478ea60d1a9c6c233230e01fc05a80b1271741340d45385835e4e129c4c22b03a54e1e118842124cd4e1611581d4a7071d1c92051b18e8e08bc8d8925aa70313c456a537f8c9619e2974c74722c114f6265853d25d14bbe2ba92eea6fb15dc94c52c380524b0a9bdc12902bd4de624992a8a2a315dc8a85377a0a61da29bac54f0a8a17b29b9c091052d40ce0f990328ffb1dc43fe53718eb242928b9c12922e6466a8e3c2fb06b9344e6898b768b3f471c2cf46678dde199a9b7c1c902bd34063318d00a6db0c343e587de9a27344c2798d16a39704a40ab40ad8732472c05651cf8aba03c41ea91cea6d70f5440b53698afa012c12952d987aa4b6297bc5c105311d7e8ef818a870b0e1497b81230ebd21d643a861ea5ef132c97b53678c964d9609482fca6c700dc125536185464a6c8e588428ebf1d843af535fa25e1aba288cce10a222d329aec80310850f8e2d988270ec2201c3f783e30006210a9adc2b326954b4e2a092d2a6b315bc8a85357891a0e6a9aac2b5049522161518884a6a7005c88040cf808a0e7a066c0cd019e1d5a9a8c8830d5d4d3e43586f0a69b4cdc15b81faa69715d487853498b824d1e14c93458022092a9a1c36d267d29ce539934315be13ec570534389e613d457353418e6208641bf533f808244423c3d33d075d051e3c38146a67b21d431052578da6495c902533b8b8217ac1b18298a6730af4129445f8256117a978c59d25e201b299bc2b5266b15c48cd533380aa0ef2998cbd1179613c45e452eb85720302928c5b3248f1584975434784760d1c1bf488b80be222a298c51f09ee19742988b5ba25e1aaa59ecb5b24a22cf2539ca73248e29d236ec74d0db94cbe19f832aa65b471c2ce532b809e094a8fcc68923f14ba604392e8a6531f741a7453d8a7a112a993c71126454c9636d84e2a647170415885eca64317042f4531f8d32155298ec5cb07d94c6e306843ea6330d9414b5317810e02a298ac4c7261e1d4439d53138a2606ec28d5311837613aa987c4c70d221302986c5b30c22174a985c6ef09fd0ece2bd83cf009a0eca1f0c0870b660f82885c5b50546442a984c57d244d492634e9248a60f150c2a083fb077e4c1600b83eaa0b7021c2d9905b07c14c0e12982e30f861eaa980c03b02be4bfe00e80c2a5fb43d41cc52fb803a02fa874c6c321d14be644187dea5ef048c321844aa5eb1c2c979c56d0cfd4bc616d8252a5df1b0c33e51dd892247723b3c7670fe54ad601992b4a5db004c00e80bca5d70e6484985d280d7012c0c3806a85c30af417048858b6a2212974c4cb07c54b9e03692e5a23a1672971c57b0b394b863da877925354b7e324911ea5bb1afc2d652db80560e5c3b5806ca5b300ac3f987eb0ee21d6c03783350b3d4b1e01392c6a5af098496ac00f04954b4e2a485eca5a315242f252cf806a068404052cd82ce4904965d08103194b26026806ea58f03c403652c58a9e19e2961c04d030e01ba960c08501514afe086843ea57b172c04e829aa577184c2ce52b98a920faa8b4d1690fad4ade29280d1042142ee2df90baa56b0204959c01701794ac625a84be870715ec1c152af894a4ab602a83c0a557021c05652a98ae60e6a953c7d70f220632952c5692501415e0219056a54710cc08c52a1808a0e7294fc5590c26174a94ec64b05f10ade2b882b721e14a6e04280aca533119c1cd52978ace19f294ac1f520654a4e0488292a5230f3c2bd928f809a0ed2946c3c70af6167a945c4a522414a26252858707814a1e321812308914a16095815ca50715cc24983a0a50300e4828527f8c92448a93ec78324c9486e2fa921aa0bb10cc82e527b86e61b443d3445d8a960efc22e84b4a4f31d5486e46538ea216ac319464f8ca6193a18cc68905d20ccc18c46f58da21bd2144c2d305aa0a2412d8554a4ef1a1c35352758bea10a416d8620a33b03448ce52738e5a1cdc31951fd89e21b3c3a1822b23fa4662904c2310196482429a4719819620c44158815108a0fe438c9264a4e3012c015806f0ed60e4a937c1c50dce139a8ffc74323fd49b61178069084e468a935c0d301aa008a03ac07900ea008a934c1ad0da20d3a933c74309e20eba932c231084e14d2931c68b02d60c72930c23d24ab0d1492a525f86c2462a92ec4fb03a9496e0b38687094149663e987dea4af1f7442a50d99f020f247bc46f7a1b21bda92ac75306fd1f6629a924f0fb2214285ac0912169494e04880c296b7109420c8b5aa4a3107c5a15161845606bc279916122a504ce19a8132a49f0cd40b286890639493686b8cdca49713c427d8afca49305f425a524789e229ea922c6cf21bd490e1178190a4831a1c355523f82ca059c5cb413382ca48da097c133025e088a91ec44f098948ee56a84fb14d948e601a8158a46f1d1c8c6c22f231948d62e78bcea467003c00b80c2a34b01a48d24321a07a0c82918c7490b9e) (ReplayFast.packedGroup 6 0x394412482630aea40c482c85430a822fac1bc834325e2409c0738f270096150c2ab85410e72041c8118f0908f64b6c1e4901327cb10041df860b002e01749eb90952315408e39c81f32033418c0ab4beb8ad609bc72882631e4e012c1248575206241642a2855717d63ac4078834513ea198c96d83d3087e408a5f5d03106860ce4a018f0917460c147d64ba385f20bec1b094008c333a0c3048ba283a31cbc0e886191d6a15d42b587370e5e1b2c5f989f32032018401b826517d60dfc86e8bed042a2a3c1958337173a3a4407a8132a03327cc2b585750e6e1cbc3658bf304922fac80c86a527e92fae397837f21ba07b4547940327de2c0230cc1d104de18645f5823d25e34f9488ec22102252fae0e886190a8209241378263065e150c1bc834506860ce45f98a8f173a05945f590af882e409e860811901b2182a5f5c0e705ca1f143f885750aee150c2a08beb280a182c2008bed177a48dc7efc3cf07aa3f7a5f5d0271fd2392c33187e6970f4474036461984de27cc1a28bf30c322e1c07a80f91bc92e1e2ba8343151e0ce45ce816506ea27cc13782630aee155c39a872f17d610ec30492f1170e197c35180c917ea1c4c1b7836309da2c045d78bed035a223230cc34517e615d4137826327f24e3c9fe865f17e9074639781d10c323ad611e837e8c3315ac2ba87370e5e1b2c30c861b06fe437410a82371d6a0184132832b215e16645c78bbb02662a0a857cb0317de2a445cf813d0662468a75ac72f0aee15d42b58fa721ba1cdc365861b0aae4ecc8e78599215e10ec1fe84011d6a1a947dd8e2f1d223f0c078804d27c1473e4fa8e831522095c5cf8331203338bc0788e909d6b3fec75a8e55239e40629f7c337027a3b8a857cfcd0d4a409a7d3c72f17670dfc36ac1ed018107462a1854104de0de40e886d52156046c08984050c151b5619c8343068a09bc131832f0c3215d42bb85570be22ecc27686d51d063e9c4ef89e1135e0ddc34492f10cc6197c4f589f70a160d8c4f889ef13c6147c11791530da642ba7d3c59916fb0b6c5be4e8393ea388e16d8b888dab186c2ba85770a8a0aec30493ef1746197c36a89e113ee0d8c4f182f908760ba47d346d58c3610ec5f5453f8daa14fa5d1c9f515222e7c5ea8ba302ca14941b7836316064fcc5d84beb9d5203c47254bb386720d0c1a2826f04c60cbc2ba85770aae4e3c5d18bb325e2197c5e0cb8b05b627da5d9c575271e2e8c30d85770a8a1cd42f882bb0c124fbc32f89f717ae2e84549852501960dd40b2822d17660d84582813d031a1e24407876307ee06ac0d783db09d22faa5d9cba105f22ecc1748e2301e23a0a5d1cbf7113e27d20e8c33906860d141bc824904de098c30c861b0a8a150c2a08735013e4ffc5e084ed03f2501c30580c3003a024404782fb06ba14ac0b194090b322bd45dd8a83174604f40d681d0a8132fbc581888f1761501e92993d697830d1413782630aea4e3c9fe8bc10cbe2f3aa02c54327ae4e44048836101854ffe13782630aea4fe49c793fd280a4ffc4fb54058aea4e3c9fe940517832fdc2cc8bc0a80b197c44f540383e6055ca00c01d01754ffe32f89f4a7fb15d42bb855725e33fec79592f11ca9226609e822711314fee38993f983f203029fbc12f08c94fd675a80f11ca94fce09e80eaa7e3036408953ef9ff63cac75a8e5501e24dda9afd35f0a694fb60be93eb84ae0caa9f4c14315f54f9e1fe85d4a7cb150c2a093cd022614ac06b860a815f02bc29a53518d121aba057c8490d124d42055c0af000602aa9f1c6890e514f86015806d27bf1dac40b5169a2d24ed29eed12f0a694f6e09e8a8ea7b31d14344861d0d5e220c43753d781ae0b3a9eac84b10e218729e9c23502314f4604880be870b021c1c253cf802e02029e6c213043a044a9bbc02b07aa012c9b4937700d942fe1fe90bea79701541df532da65a0e52978c57d25e1473e04391cea79308d408953c790fe1aaa978c02b07aa4dac02587e90fe61fac82987710eb64bc29e2c017052d4aee1658294a39f00bc8e7438584860e12144d10d05111e6e291879aa34708bc8d140ed845e03b28fbc0df23ed199e2af86668a631cfc29852458ab24aea904c4f124891c6620e871886431084904405b80b60c8292ec22b24b9480e3a19202a34b08b48d2518f884e463a9d2c583274938f62138e3ca70b13cc9c253bf805e0e62838c56120e14c362ac930ca56f0ddc95b51578836455a997c74710f94a2e15193be9c7f1d541bf417982f238fa93fc171265d4666241928aa1f708ac8cc4879870243ea3f3c38110f1090612087e6a0bb122c93f504b81b24172293c52720954f0e109821d022d4f0600a9130a6d715749b54c7f943a32042108c7ea77f02142da8280a77b01040fb815ea777418c0af53b9806a06840ae53b78b06161439d53af8a1a4eba9dac68906354ece2b58276a763024404682d2a75f113c9d6c1bb09cd4eae39b87350cae44c29d4c54d0a8e16b29d3c05d0779117600c817708b94e962dd85650aa94e8e2c483be9fbb01641114a35946a28ec20e8cbc946b109c20c8a349fb73f6c213842514793f6e51d842919b938fe12e832a9c7b10ac6514e33846a03541114e319c6238cc7ee83cf1c7d38ce7188e3d1c660f2c71b4e319c623f747ed8e3e9c6338f47184fdb9fba))) (q (q (ReplayFast.packedGroup 6 0x18e32f873f0196149411686ab110e21fc3c887ff042249ec3d3818d03220fdc08f80890d9e04f40a08063036a1d72447c1c503760dc21e1c3c3147910e64df82d7153d0f0e16b8c2486f3017425683c086ab28bc16b8c1a84ff0d5417e4249887215ac2ba8577065e01942a385450a86150439a87390e5e098c12483c31746105c1bc90dd06720d14978810704fe3bd4305937308021ebc111835d111e31bc61e8caf19220ba413d8f371c0e0f3c79c488f82c61cd43978eff06e21c4c2768fc515d229dc4478ab69f8b08bc29788490f1a063409e8b751f4f22b4595488f8e8e223a77fc0b102f613125d1c0650aee15ac21c826307860de45d143c3865e1cbc1e18417087a182486e8339068a3bfc52b8a5d137e2854456c22f11593bfe16b8c43180a2a7c77f8c3c87870cbc2a0872f06f2437419c8345078628bc52b8a5d137e28541178fdb11590f0e16b83c31886301454f8c3d18361d1c794c16523910f0e3049037078638c465a8caf18aa2b0c77fc231115b1a240b287471dfd0f0e45683c29dff14d44248b7b8f1a1f4c4418efe8787182439c83c3219e005c5bd4effa76a063418286aa98173ca477f443980ca092413185750aee0cbc397834506f2437419c84390a8a2e8c978810704fe105c81182d90a8e150c2a087350e723e9c305937307fa1ebc1ae822302c6302c6138a9b0b321d1404f82d9098a131c0bd84a90162127427584ed184608bc296935f108e1a248628b07270a3002605cbf918322a6460e8c0b0e9208bc17491689f4f2e8c77ac609086910e616c82dd0ad615d42bb843913fa281c4d889f90e8a166477a81650d121abc504887f06c61f3c4fd8f5d85d24ed221cca2b0c1215ac2bb8541087218247ae4ef58b9e197c77a8e551e564ddc7fd4f5d9c620eec456c6090e7212b49d1801701be22b2794c61b0c2e3c2277fceff0c263bf277ac5cf0cbe40c2770c165175e490c5f64baf8d121e243c887cf110e0c6c1748baf06c62fd4760c73f0cbe1aaa722c7471c6f08bc29a4e219d060cdc30c4df983c202ea5f5c16523192e8e2a18541204d2df616d806914f92dee02e88ada316425416748ab801e1eba3fdc7ad0ff64292129c2530f561f0c16f47af811e07840614619935e0b6c53e45b196f60b6c4f043b580224f3a0e8cb7d13c906163f48759076903de1ac80992315019639787370aea15ac8e7806501ee1b2c1bf8bf3047608dc5478b01066e04f47eb8ee10cbe44f49c78bf481ef15d42b585430a820cbc1bc834517e609bc124834306722e7407b90af151e1a245f6822f02771d1c9af40f7951e2e740b28545027606145f6874701ee48da0c2ca8f13e62fac7d3413b93e603d407c8e5320b2378a032d1cf03a215ac2ba85770aae1cbc39b861700ca1b2c1bf8eb5042a08ec11b8249030a04ec4d782db14fa18242d8833327d629fa09dc3371fae3ee47e586630cbe030474788790fda21942eb90710b6a04ea2d8c43d1f95061630a861713ea3a0c5f78a91160604f40c2833127d62e7a0c2cee128063a3c07891a282773f149f38f4280cb074430b91cf0ad615d42a2826f04920de41a1833900ca4bc40c28e531c92041c8118df9027609fe39c82fb05f20d540968222830b0d0c542837904de0ce41a183450492098c19786150c2e061497885430a825014305937307de036408c902307fa2e442b5868902ca1abc43f87cf276a0ba426384671e520c1476088731de906161bc8575173e059439a872f246a2fdc389836f06c613b4a04406586720d0c1a2824904de0cbc2b585750aee18640328e531c6e185c72485450aae198c32f81851bc621e43f6886520e2175c72285b507fa17547074185a8062e8c6fc813b860a3882032c343150a0cbc1a283430672186412486150c2e15ac2ba854500ca03de9ff888710fe220442687910f9e1f2409d830f0cbe061407b8227138a0dbc4fb41858a6a06340b28b9a8277060c09e813b01e227844e2827f276904ee09c8eb327de197c18282f9276a0d8c5d040658ad615142f894031746061409d854326e618542b5857527fe221c43f87910f9e019416d89e102ca21f49da818d057a0c147ae406580ca277a09dc56b030a17c415d86090275061607b8185044e278476b89c504ff0ba41b089e28277185430b93ff110e1e443ff8065115a22ac4f082df13d2059443e87bf031a012c82980290276094c066858107f101969ff88870f2221fc034806300ca2e3c3e7856b0aea150c2ab83750d12059443e818d276a08fc0a1813b060a0ba43d78dcf07020e5c3d387e90b623d2c3ab827f01063d7405d836105314ffe357868913c201a45c753e583ee056a812c091059d3ca6073856b0aea150c2ab85410e721ebc8128f29020e012c96d83c927ca40529fec13d27f7452c29a53f5874a128a9f9c36305f94fbe7598e61060a3a02981c18d040a073a8e7c1d10c262f327d3cb9d151e151482c9403174637f4712813d05d22c041b08bae9ea70dbc0604f219e4215f4025930305760af49b98f5297d701a45de41d18ad615d4397873703a22fac3658fd51f4e2fcc19b90dd151d3e9e5f5872f1d6a15ac2ba90310e6e1cbc3658fd50a8a3e9c758837f21ba08549f7832b04ca473c72880f1066e26ba9f7c303060e3eb48238f08a0b31cd4397865f27f62fd25f5c56b04de) (ReplayFast.packedGroup 6 0x336415282a11e8a48246608c6116a203440b2836107f2402414a82f9190a0f3c1748f38a41308bc3a185351092220c32f88ad0d562c7c38e93af23fe13c462d4cd98e8614d4423886b108a203c42488830dd64824a128cc119b24674447844f07b613aaa12c65f28495136a2b8c26a6631cbc75a832f194232944568c4e90630e943458830a52311f427552518fa60c6a723ce47288201942fe946f0e5e3ad49308339065e2a44a268beea0131d0c8c64f2180c2463272acfcb1f7e0f1c7da4e4780ca169c72394509ca740247fc83cb1fc1391e032872f28823ad420b93e70cbe039c30682e50f8a1fc42d386a1098e13145428e470aee119c2ba85571ff209bc72980670731391e24f84670e5e3ad420b93e700ca18942d386a10dd617f430685430a824a44873848d0922098c1378f211caa38ec08f8dfd260e00c49288e46a52315dc24f84670e5e3ad420b93e700ca169c37585fd0c1a1cd413185750a8615041378f211c9e047c983916926613c8607382e50f8a1fc43df8759047a4a443f38fe11e420efc02c8112a8df2f2c5da8419178551b611785310cba1c74901546b8a1e453a936c74724d951a613d82e91e75519e1139465827a518e96586aaa8c30d4c14a545f866e22b4506545d8bfa10daa2dc68924ad45568f0813d040e082c8aa545998060ba46074f45827a3d12a2bc8ad17f5478611680a5027a4782a2ac7470a69514e2108bc2a78f49ec9e3544b8f9e512aa27c337289e2fc2a28c5710c69513e39f8bd3175a2e6c29291f98da20ba40b291f8a89b51245e7544b8fb60c5c15e834ca89322b45c85447a29614baa22c3370e8e50c2a21c13d045a3d14078943ca88301942fe85a70ae210dc31a543f8cca3c020c9c419032550f609e90fb09f62124423878d218a062c1029388a87713ac23e851aa1c7438c9c446f78e8e197c27d86f721f54f6621293d8a87304f40a18b60a7d304f49f4543397de0cd45cd4e078d120dd42f8836106de324468b82e90da21cfc394c729276931de1b78e06989b1d1c11788ad0a6a313463b9433108d50de3a388ad28622caa7e6c5f106c20dbc5118a5b0da249ec32f8fcca86721aca195435845e22b429a89e1108e21aca188af106c20dbc5c68ba12867197c36886f0a86308bc29a8847218a04f49fd91a3040a03c40e7525786ea495aa11d42317d950be19e86caa85b431c8a94b5f96be22b4591542b972a22b45ee5427a8520b5c6029427182150a650a8a25284f05947ae54258de21c74355542394ae0b5c61e542193b20b5c58a4baf97e62e745808165175e089ca1053d98b324f62a10c13d0319507e32f8bf080cb15c4032541d8e5e1cdc1a286ca9d073a0c503c2d905ba281a2d8c5b128370b6416e89f883a307444fec2d905ba27f29eac42527a95066a0c82dd05b62e12a0cca0505b227c23fdc7fb2391505e331912aa82b1ce46038c7101ae03dc8b79400a82705943a281332486186ca08c791110e4d42628c73917f2314c30480d701ee3144111841f02c648da8c9ca3105ba2efa41ac9f517de2e7c0348165280120c68c983f8902b05941d2868b094620c441a88150f26455c10081909fd740247f5540982ce5022a07c165276950363a387d8a817059409e9154a8130e9434384a28fb308bc3ec54078e9214d28aac22722aa0632995c59926554f562cc93d4a80b03dc1115007a00e392aa01c689066a1aba9eac74927aa14d29a9c535109221143e9880f07f24d4c5ea51dfa3be0632841c61b210550063a48425231948f691e84c6a7ff1cbc75a538b8a8e4e2a9f7c581076d4fae0e281bd08c54f9e1978bbb21ba498419c8a83177e22b45c750818e8e064484086aaa79f05f41955353a49e2e4a995c74510f94bc61ea89e49eaf00640404f519eb63d441e38f56a5773ac46f283cf1d4548d6344816500c5487e5c98b97074a4e4a7fbce511fee0f2480950079fd20f2480351cf846214d43c1c78301f547262c0932a84ff04c413f5169911e13a20ebc1d703fa07620c9c7472345063e0c981ff031d44e60a29134a19f08a427d90fb1e8a212442380f10f1a431490f5023840a074a7e6c8910de13d1627d90fb218e076236ad139219e0b3a124c3bf01be0b3a032c0650492408c397837f042a437475a85430e6e15d42b582650d960cac36a90af1e8a3f341da916908793f367a285431f9a0ed481b91698c120a5a857d04505ba3f5a838c49f0989416626384c508fa12d27e6ce8b054a3f32812c1bd0d01408e12480650e5e408c1bf8eb5042a08ec2b593b30e5e1cdc2ba86cb204a3d1482c8fd704ae10e419b8c4398860b5c52e505985ba0b648228257140e0cdc4d85045a08a0cdc19989b2a08b285c19889c0a04b150c2a0873705964aec1a99353052d3d168128e91053e3d12813ce93054a3f62812c2a5054239a2811c2490dab1cbc1bf8eb50da93fee4e3813d13613f5e7eb833706662aaa7ebcc7506622ba27e2d0451f9a184c7e54f379faa38bc1ea8fba849309bc1244eff988a0b5c52f4e07811229726fcc08f1bf1340601c80809837173c6534ba3838a0d723b5c76b00e52d6e3449083234928be02593e0913f036c81247a98afa4da43d4859c8ebb197c5ad8534828308bc0a041b58cbe34020a0c6890a6103de10e80f7059d047e7218e53078e38ea044c89f1a35)) (q (ReplayFast.packedGroup 6 0xbaa288c16b27e90eae44186b10cb24902175c1430cc6518a0ffc165045e0cc49fe40cda1e2046a033c38f0caa1552023c6030c0e1824032872f0be21cdc86e907b008e07fc5468bd3173651e4292841b06ea0594033926124aa27c41128215046e01a406592d515fe515c25a845108b22f745f3813f035e1d7a033ca8d1736059420d891912360aec5f794330b321d149959351110e21fc3c887e50ffe1f3c8d293b505be1efc82991c905d60fe41ec8067019907fe023907b0e5e43742ff860903fe498421e8a8524aa08949308749084a14d44248845105e203c1d5851113d227848bc89ec8a2348fc3a4918f0662487a1d5d255044a1d24212853510921e343978345046e498486e84b704a7056c9f48edd04a6062c034833113c1094e102816517262bc48718b9483ff1cbc86e84c50bfe181c03280470e92109483d872f21ba180c30482bb0e6a17c439b84cf065e0eac5438a9114fe1664344935126be221c43f820103fe08c43ff87cf07f20c741d483a704a5133e86e837f042a4b5425a838f098e11442aa43ab845e1d2421285351092220c2d6907b065e0eac1d684cf02ca51d4a0044cf921a2e7c2aa859908ba1ab432c86630cbe2e545d0845106c6128617b8656875b27d445689e087570cbc0738069087a20d42cc826f1c91011e30493e7008e2eec39790dd0e922a0c83d8b8f066249844f29255046e50c457a404797762ee430493e720f61cbc86e82bb0be2147c3a4804717ca2a445ea8b9f02ce08bc1ba868b0a6a2124422882f0fa61e9c25084a308820eb41d584cf13ea094c75a832f24c5133e28f87350be2032c190876307b613440d584eb17d1011e3a48bb90c124f9c83d872f21ba180c30382bb00ca17c426780e71d6a0b7c19787bf0f8a414c3b78047150e29fca3d8a890a22196432f86b1152621241b794070456298a023c22f247e46349fd802900da011c026804b26a5133e3a48bb90c124f9c83d872f21ba133c28f87350be22a1c53f89af15120dd40b586890462032c29a8321109221141ed882f0f4e1d8c25084d1035611048e2c4eb1515133e3a48bb90c124f9c83d872f045e14d4424888323ce0dfc1098237238a08bc29a8847218a1cd42f88b93172e278457891b1064211041ed84eb1732132c267813d03a5479e83d832f115a1d2411785351092220c5cb86870d5e184ca1a507b8672479c12b907a977318249f3872f21ba180c30380650e6e4fb49c9926124aa089410a823725aa2eec3a48bb8a5ab4b541df4bb98a3e12d41c78535176e2a0c5c789e515ea21142aa837502ca032c22c8763035e2ee29c9cbbf0c124e4c9f3cbbb083e2eda9c9cbbb28fa1cdc9f6872f21ba182454193e70e8a08bc29a8849108a220c407939328fe471619a87d98fb204cc8e29350a8ff4e4c19788aca72727849c98b92a8fb2eec24f82bb0ff61d1439b93ed0e5e437454187d9171d4f9e9f38eb4a8f723342aa491392261552a3cc91d0aa94fb619c93eca8ef24542aa46b18d1605ac39a8737105e1f4c358514b845e04fc8a5912ca8eb018421a90c0a3df114426346b1894247bc22082e70cad1ab635887170d590fae27181c307d551ce387867aa8b722bc2aa545790622f8aa29d45d0c69511e0948491277914463a386890d56221c43f884d0ffe1f3c29a820103fe0fe48e4831c80cb144493c8064a8831a249a882e926be21fc0ff87cf27694f1e34493c6a6631d1c32f91bf0a5948264f4841913c946fe4248847110621ac355871d22293366a2989e68a2314445678cd9237e1cd439792090cea0d8ca208eb50e26142c28885f124c20ce428f8ad3154e2abc566874728b533662888cd915a946fe2888cd900ca177c56a50e3883208ac27c90e29d7b025414b4e47994e106466145119c8e51049309447237e151403285ff2882105c904945706de0d8c31287350e5e19d438993310a860a5475a8cd91902144419c827b027a0be462e849105d23af2a23c0652882105c904945706de189439a872f0cea1c4c28584ed0e5e3ad41978339045e14bc42390c528e605944569447027a2d42a39cb1f18b604f40d79388a6632f2c276872f1d6a0cbc19c933128e304f458188ad15e1515e66c841728821cbc75a8ce1065e0ce4a284b2d96f222b4596545199ce22b4631544d89d6086c25a5331845e511c297820502ca211c8ce8af0a413510493084c6a37f15ac66c80650bfe482403285ff19b246fc20b8625266150966208c47115a3022998c7350e5e308c614822f06de0d8c33a8b0b181a1c4c09e81ad09da438a8dfccd900ca17fc8df92098c6a177c61451bf80ca17fc66c9441082e18943978eb5065e131c19e86c30e6a1cbc6118bfb183e30a4117814302ca1c4c2769446a33b43149c4483182d620c27a2c6f309a6074a66cccd91c8d3ce68df86f49c8f01942d3945099b3336456784172882498466c872f1d6a0ce419787430a3e17c45538ad30d12197c355888710fe213493d90fb155e0d845364cd999b201942ff85fd2882105c930872f1d6a0ce419786eb0e6a17c46118cdf18ba32f41bb873f0cbe1a2429286ab098a131c443887f0ffe1e9c8ce86cf07b63354447844f09d5336603285ff2882391c20b92610e5e3ad419c9331065e189c26284c7289a08bc3a18535108a203c03285fd0bfe15142a187350be2) (ReplayFast.packedGroup 6 0x6dc39790dd15091ca6115891a8d634f340fd41d9835a43920e8c739022602d40f080b120d106de0db926103a106de5e781d1008e1834394872f06c20dbc3a28eb5065e06dc1298b8d170a2fc4a0f8bad249a2e6c36882e902ca1bc4a258890836f1cbc0e8823d06c20dbc75a832f008e07642a5860d0a9e182c2f882530cf61ac417b812d036e14aa394c72f03a208f439483631d6a0cbc5778b9102ca245457f8bad044e2e5e09e8afb85d2063490b93b4922b0c5c57d472983a21cbc75a823d04a61ca43448165065e1d1448a8aff283e519a394c32f047a24545cd4531845e14c218bc22f02ca1d14456813d0c3650440c641d98e5e074475a832f15de011c03287350be2076418b836f06c219e417c872917122fbc5cf8bf717621d2411781650da20ba48fd944b17ca211444893af17d213c490e861724cd1ca639781d106c20dbc75a832f008e17c43a28729171b1d1439781d1047a0d841b78eb5065e1cd44f58425171a0184a098b8e93d708bc29a88ad10922e844f588830cbe4ebc9c18b96971b105c20f811901b22f0a4f5cba1171a2e6432f88938da213c48ff431783b21cbc0e88eb5065e2bbc306804700ca224c5c48bef16062e7c1bb851f045e059409e8bab06c62ec40d682e9177227ac32c93990f9a1f1c10887cf057e0c5a5dcc1ad09da142c9c48be90f2e1f6c9024bab960604f45f7874917ee2ea627d89e89127076439781d1047a3ad41978aef008e224c5c28aff1736089c0b2813d17520d8c5d681ad05d24ed43eb879d0f224adc0e7818917a6027c03093f097532bbc0ec872f03a23ad44498aff027a2e6c3448165044e1d14197941f28c52e9e01d8156972b16ec2f348938e5e074411e8eb5065e2bec48a872f03a20d8c11787451d6a0cbc39a813d172a19649668ba7035a224c5c84ba78e8a04f44f484f309da2e345d58ba91126113c0d584e6972b1cbc0e88eb5065e1d1409e89e909da183403287351771224e3a2941303fe502c0308892922b2bec3a289151742504c0ff8061082e107c08c80d917ad2bee5789413115a018420b841f0232036457c4915845e1d1448d41d98e5e074475a832f15de011c03285f103b20dbc1b0867705f21ac63588bef17be2fdc5d886650da2480a358c7450d621ca65c28bad17362fc4a0f837705d21b440b286891b121ca2358c22f0d622f847108ba08d63147c32f946d172a4f1c5d341d98e5e074475a832f0d622fbc5ef8b030e920762358c7450e5e074475a832f15de0604032867d27d2056c358822f1782245457d8e2115e1245639781d106c60be43a28eb5065e1cd44f481d909da24545ca8ba70e2650ac17493a50c363b5a358cbdd15fe1ac45cd4e2182ca1a241754bc197822f840ec8b04978308bca36891b15f52ee61d58712970717149b94b7da25e1ab2577c1d113db1cbc12949eb87564e3a4f4c22722a62124423878d218a408c0c6491b89f6197c3cfd1bf22a5187693d86d111221bca30cc3bf249116c627e91e28b074e8c92444cd8b0616b21d5c5bb0bd1094e19c8eb483b308bc09e914b09f244b4102879e83a3011c39a872f0be21cdc86e861904a649541a28225042a08dca0c8aef03a21d2421285351092211c425878d218a21c40ec891b02ce13342d883290756192c179941d06e2165409e861d031617345be871313c613b441c44cd808e1cbc86e861904a64954a0c81d10e92109411b81ff15dd0eae023872f21ba18640ec891b02ce094c92a822528320d140e88749084a14d4422880f10921e3411b8aef042a019439a87390e6e0cac2c589eb0c0204f40c58b7d13be27a4068915683b3094c25b81d884a70764023872f21ba18642f88e830e8a5064129851f045e27b448d868702ce2e0c2d88375066a2e041d588530c3610ac424887d26a2277c8a98887057e13b410881ab099a27be85c89ee9707011c39790dd0c3227b448d81671d061a1ca0c822f0e8a0ce41bf823715de388409e8bb9210606324f6c0471d06506439790dd0c3227b42d88b81084a07424f6c0471d06094c0ec84510a9618342a7860b28321cbc86e8065067249240e885ad080216642128e211f95246e5c182db13d9094e0238e830e8a1cbc86e861900ca506448d8b810b620ce4129837f046e2bbc7108bb9845e50c409e89ed02ce4fea5c0c3351159246e20f842b177227a238cc6052729094e023872f0c1a437403287350e721cdc19c93cf0b1627ac30085bb0b5a10f47108fc483b3011c39790dd0c321cdc38c891b24aa0d141128215046e50643a48aef09f204fc8968849108e1e34862938903b206b412982052296062c07889e3066216c457ac2f306512bbe57782db1389094e129872f21ba1302129c0470e5e183486e86190e32246ca0c8749068a495411b822500ca0744212853510921e3457a85b102ca2e041298bb98c0a1804a2d4253887a094a5c0c42505b601a448c8aee95eb1834023891b24aa1cbc86e9419068a07442128237042a019439a87390e6e05e4194832b0b1627ac300843d2746492409a93f317821c6430c93e902b619fca1f49eba8b6155416d890a92371cbc86e84c68e332e0416d89ea8947032c1d2871907f2128c4078717235d011e02385ff1799246627c813f0a5e20d68a4818a8f8b11549d6475f8c121cdc886845d0d011ac60b28689044e)))) (q (q (q (ReplayFast.packedGroup 6 0x214455587d31106203c1ba868910620fe43d38add07460e9c2db84cf105e0cbc0b19351276a1aac3d0859705d2197c268853e89471d1c30485ff206e03dc03286030c0e011c39785f10e6e0b744db907b0b3226cc34484c5099e0cbc9ec935f0b9e08ac48940f781ee17fc251922b0e5e291475a832f20f631d40b286f500c2463492190090e2e1e2468d87cf06c60c6c1748c96948b18242ff8cf5196a01943018607008e1cbc2f8873714ba41ec03480cb18ea20c468584cf065e31dc8f08b74905f47bc25a44a381ee17fc915872f20f6128c11e8eb5105e1bd4197874905760184134918d02ca5052417c72f09463ad419780f720f61d242ff922b18ae059479086f595fa4302251c0f720f61d2402382dd0bfe1824915822f00ca180c30387350e5e1cdc52291930946285c29a8849105e45e452684cf065e1bd207bcb0315e6035c3a3822f0bfe180c30487390e5e08f475a832f15fa43048708061160209a49eb80f7113e0a64111925f06c6058c59e92430f1a21248a984fb19ee106465b4b058cda131a581caf301ae0aec397823d1d6a0cbc83d8afd218201841348b01282610946284b01865e1ce40308269246e03dc8b74afd8bfe3bd257cc03d20e52bce30485ff008e2bcc83d822f206e515442585ef215e22b450a8c6718aa01a4065943701f60dbc1b082a518992bce30485ff206e011c16e907b28bd2a2e3a481fe94a7452c1028a52951314343e24a53827e44d24d3ca15066a04f44d3892086330cd418c49a7942a059432f8a5f06de0d8c4ec9429027a4a9a466c1650d122dea37ac165045e1d240ff853527f6276c423814306de0d844358a4714c2289c2e792310dea2334529491393860dbc4d644a38bfe011c032907b221a244c25189a705ba252419a88e6934f22cc19a88a68947011c2ff86090945244e4d382dd118d128e2518949118a239c5c6898089470b7445988bb114e107c45641b789da1272076c22f0e8613dc8a988490f96050c332830e808f03b41a380ed036e011c03284a291e34e8c03384b4894716ac2fd85fd0bf217c49309255283a0894478866b096e51eca2d947912262a2c5798a8902ce128a478d255046e0854109941d24c2130457c947711e251e257cc7370cd219241b884b521f24f141df48f1a8f6516c5458555123223c2579c91308322a2e48785549513245c8984a8788320e945438534923313e409f822d00d2109c2978919108e08148ce4a87a40e460253ec427241103b639790dd01d9298e7298fea93df08c4210853493d705949cc82e928961f1a4f1c2bd16fd27860a1892093bf152c2a7860a938b074c269c4d3222926be9d184b4924305943449462836f06dc5e6491d8a1642e2466c4ed0f8903b654280ed179d223e3a1813d17510eb6110811881db2f2c0db8bcd01da17f4a3740ed81da0eb43978eb5065e51223ecc221022d186644790b8875b1cbc12980ec863308bca2a912f0fb103b60db804700ca1cbc39b84c706322e245f9892113ea2a445f780c90bf217f42fd913104622f5421088cd06fe085411b8b0301da2e7c5488331075903b65ea837702f20ca4173806705e62ec40d6861917ca059c07692b70e2a1f841a748cd836e2fcc2fe8bd517de2a440238b890e6a17c41978339173e05941d6836f06c22fdc5d887430da20ba48fd944b17ca21149d7938717d10eb65488b9f02ca2fbc0db8bf30bfa2f54210851f28e22c0c0758bb106c6433c5fb4319863227c454688cd0e5e0dfc11b8aff042a06dc5f685fd17a614941168337027a24745cd81650d120eb248ec1b717da17f45e9852500ca247489885fb0bf21cdc0bc832900ce0bcc5d680eb02ce18645f148cd808e2e141bb81b717da17f454685f1067223341b78361289d233619c8b9b0d122a340b2832f036e2fb42fe8bd30a4a08b457f813d075b03ac5d6836317e2507c39f94628633131c1d683188fb31d1c3ec43198e5e0dfc10a8213044a1d1c0db80650e6a17c439b89c5151e26bc46685f90bfa17ec8988a8708420c8429a831907b6211419987db14fe0ca4173806705e613ac54090b315150c660db8a8f0bfa2a1c210804714fa03242fd85f90e5e0dfc11b8a63042a084c11287470a3e019439a85f10e6e0c8429a89e107b621145498363150206b418c8a7f0652476403386d323892716397837f046e084c3a381b700ca0cdc5e685f90bf6278c4e2945b027a277c4f449e3836e1cbc1bf8225042608dc5e685fb0bfa17e419b82150e8e019439a85f10e6e27844f18ba106c62be457984210642515445683db108a2bc43ed832905ce019c85984eb15f9278e5828bd7084250c24f0c7470e6a17c4375872915f21084190933107b613b48b4924a93bf13b427989ee875b131c1d6836106de0cbc3a3851f0e6a17c44ef8a9315020ce43688a7f23f61a245449257275e2a2a4efc36106de0cbc3a3851f008e1cd42f88b990cbe0ce44f58b010bfa2eac4ef89e113c60ddc8fc4bab845e03e42108b9302ca1a248404b01836e27cc5ce80f91dc10eb6542832f036e0eb458089c50bfa0ce457c8b8d15e10eb61978747036e0ce45d785fd174233641d64ba199b250c25ccc32f036e27dc5fa83390bfa2e845eb8b8d884222b2577c4fd1e891ca639f8728922b05cc25f431985d2212442287d30fb60c6415e834a836f) (ReplayFast.packedGroup 6 0x13c459381c508aa139a076c747045e147c02382d700ca1cd439785f105e622c4197833901da27744648a2914321554344816524ae0bac52a8a89149103b63a3822f0a3e0b5c1bb80ed0cbe244c3cf8747045e147c27684f1124e1a2446688530da2287c45a87c51441249e4598a0f14221f163e285549227272c4e486d10d122802458c37f046e0dc2179c747045e147c16b83770be20d844ee88a913a2155419b80ed01a20bcc4e989c90d120594466884910a61e548a986cf035613b485c89d48e2f1d1c28f804706ee1cbc2f887171d6a0cbc458836104a633942f88c5f0e8e08bc28f8689119a214c3688c8291633ad41978747045e147c1bb8b770cbe094c5958fa70d12059446684170d5642043dc884910a621fc03091530ddb1bb43e7811b249e027c15e82a68e2f011c16b83770e5e17c44ec8a5f066e08dc1b0837f144a0ce4368942727c628521f5c1410a7e019439783eb1d6a0cbc52287171161223627981af11191c5e0e4872f06e23ad41978747045e04f448d89e909da13cc4899131199a1c5c66d4913871e49bc4cf48b18e5e3ad41978747045e186648d8ce487d7011c16b853f07d60cdc02382d700ca291430c42f38e5e1cdc19c82f306fe085419446198e8e08bc09e891b13d2292446484ed09e644c430c8a5487d71d1c1178a5f066e246a0a0c0f7184605041b780f716160cdc45880f700ca0faa458c0f70a7e0504458822f1fae301409e8165031a1e243e78363276a0ba460848b180ca1cbc4588eb5065e30941f5ca450e8e1cd409e89e909da13cc60f83eb22620e3c1c684e3125d0fae2fe85f90e6a308485c845507d522c661283370bf617f42fc80650e5e1cdc19c837f0426085419480670e8e04f44f484ed09e605845018c2d084251120a0c0f70282308a449c4191159050607b853f0282309403284c7185208bc2fd85f90e6a197c5858361124e15545448c0d112630820a0c72f02823ad429f80f71162072419780f700ca0dc461182270e8e29145298729126e44c409e89e909da13cc38b8c3a91630cbc61e888f1889050619b853f01ee019439a85f1028224ac4898ad90bfa22c44988c41162630bc60191310e7e0d8429286891512303c92b8c38916317f445889e1141122c63a3822f0e6a2b7445889c713f244c4466836115121f7c4fd920514052b762fe8add15e62bd60b28689045e197c45680f921012bce2fe873512462ff4898842115124cc42788c0095bb2c1c5c68b0c95b330f458a8c45180a147c117874706c20dd43448c110da228064668852922724ac500891294bb13eca16925c9403308c5008729141128062fe872913c330c4210942492571cbc4958add15b20194397873711e644c419c837f042a2bd41b8492b92260724032872f0e6e0ce41bf821506e20ca41798929a782092a489cc3d0e5231120a0c53f01ee17c452e81410bfa24a44898a051882300c116873f0cba2782489c747122524a65008c33125224ac61b8bff18560dd434481650842018a0a0cc3d188a30d40a08c0494bb03dc3978a5d15e60ce41bf8237163251b45894af395b22c3a56ecb1515b308dc19c837e94bb03dc0e48a5d027e056c33d83390cc63b9252ec2271866294e61b8747123529163a38a528ebf0a84735453f948a03dc3af804705b21cbc75a836f065e0d8c29f8b171826094c4728c068a7f291407b875f0e5e094c75a832f06de08f402382d90a7e2c4c5839413115a018420b841f02320364586453f8e5e094c1b18eb5065e011c16c853f062e2fea29fcc0328b214fa522c0f7008e0b645228c26949b171414a4a4581ee1cbc3af8eb5065e1d1402382d9148a31041298c030d12059432f86ab10fe1f3c18d945906c2519c5894a45808e0b642f88c29045e173c9ea8c16922708bca368e2118111d7e02386f585ba0b644ff4597802e037c8c544d1866e0baa267d2cb0d5d07462e78ad481ef019426881d101ee17fc57181d101ee011c16e89bc83a3133c0e885ff19c5074626780f70b2e1bd406b872f046e0dfc197836106de17c44d18d19192641ec3a086d118e247ec683826f03a11bd602382dd14b1165e39789131d6a0cbc26780f716e241ec6388a45099e244c07b806513460dc4262872f1d6a1bd413485970ebd29161b188e51925244e02382dd099e03dc52c48e585d214fe09e8165044e06343c583098f920c22267c0f70a7e133c2ff860919de1494472907b18dd2396397823706fe0cbc0b28e0691c7005412544cf81ee17fc29f8b6f044e32bc3048cef134201940238337027a238c4f68c6f0d1205940c687890f9e20ac18d924f28120ba41268d0519224f5c267828f0ebd238e657903714ae01a405291548a7f14fc03284d18e5e134475a483188ba1144250471788aa49ba2cbc28f27ad14fe02382dd01ee182429f907b0b2d14fe07b907b008e0b7450983350a7d165e1b787451486284c52d85250d12173c7e6453f8e8a011c16e8a1313ae089c09e81650d12063449087890cbe1f3c52d831b06c60ba451144a388aa482c32b40f7894603da268c26f099f43c485544a38e5e3ad413786f4874f23bc1b788ca81ef03dc2ff8047074e2ba416e89c0874f18242ff903701ee019428f86030c0e1cbc2f887370e8e128c47389bf1586239456c88e3221a08c4065863d0a6a0c8483d8849108a)) (q (ReplayFast.packedGroup 6 0x21fa449c73f0a46224a4f5c227027a4c0a4f0c2e924d1276661f82db1a29239632f88e493a32aac16d8a9493832ba455082db1381271654e8ae305b626f24d3c37f042a0caa4cfc61b265d251600792b2926f345468d84fb16e924be52c8a6109f6276a495ca4f1a1a0b6c61c451192e614444b549298e6a1cdca2647798ef202a2493c3c725c524762d385e10c6907f65948c7303fa31b2489c4fb1e7123c65f58c7491cb04f436889ea919b1b44a25887e916315b42f240f781ee1cbc1378eb483fb089c0fe48938d0e197c93d887f24ed20ce0e09024865b0ca4134832c906304c4340482fa422339a415c82b0c36184c725482b9c92185c72847d981b2103a3e4c3370e511ce639c90188f8b14ac21a47b98ace13323cac2350172044a38ac58907751bb610a911c8ceb0db403340f780ce03dc12390f681ef019c08d80f7098a19d4123843502361cdc06c84010226085425a882f071e1c6233ac067056619d21d6c21507591ac609e91e28ceb019c07b90a9098a17ec2fe87370442016441784b5071e091c898453f8aca1332288c41912c1128e33a938e857f1cd439c872f057d12867fa902f078e40421f5c64b21e50d36047808d04450d2e0d3837e859b1ce416582cd28090c3e39c8a4d1d7a4252072c00f0022039202cc059077d0afe2c5826081ef1cbc86e40678e5e437403340cd83b6030a033c04700ce03dc0668a9b05b22b42076c2132379019e066853f00ce338a066c0cd0e5e03b475a836104a60194263830f23360afa187c06512510afe26280ed046a17f403287370aa6117417b90f104de0a9c35840cd898e03b4032872f057e094c06683630c4a092c009801527820bdc33693ab08fa4e3a179c12b02ad0afe2fc80ed01ee0194397823d1d6a0afc9a28296857f0dc40768065098a0afc878826f02250bae2fc85ec819b033407642bf8bf217ec2fe87350e6e087411080d511e20d72153c48f08fa4eaa0fec13d0e2d072e3a189e8819b01943978eb504de03320a0c2150fb103b6076804702820b5c4dc414181ee2a6c076c0f700ce011c51f82d7184d034609e82270e7e197c4904067839603b403383630e5e3ad419781fd0bfa0dbc0a080650e6a1cdc4f680d1165224145ac8b41166a1a241749131281e1f5c3e888330fba14449028b6516d2117458284590941034609e80d111ca3172068c2270bfa0ddc625895b19120594898852501a206343c48763035606bc647891d098d072e3a3822f01da019c1b1872f1d6a0cbc0fe85fd06de0504023806513da072c15382eb02860bcc15f8165115a0ba420b940f0fae1e44921806101990bce5af8b3f08322d52175c5fd054e1d1c11784c7057e059457d42bf8bfa1cd42f8873711ea2c8458e9131150e19b44188b24854f2c6c5998893165d072e3a38735039604f44f484ed09e6131c1539131071e0e342718944854f1cd439b866d0946316a033c1fd0bfa03b4023814105ae03dc0338a430a4a03441b7804705ae275c1138377066e04f41b18a4d144609ec0d682a70672284c0b282e904221f841a542a780ca466c75f406783fa17f4076836f008e050416b833700ce0a9c19b82d703962832153c9c913a20bcc45640678bf617e41b7804705ae0194397873706720dfc10982150652019c4e783370e8e1cd409e89e909da13cc2738a3883fb03b41b7804702820b5c29f80f70e5e07f475a832f06c60a9c5b78c9104a609ec0d68c6f05d2503c92c834a854f1d1c117851f06c61cbc75a832f06de17c44f682eb18be1a2446687df1092454c27681cb166e09ec1749257281e0d2c5b587d7035620cc0b08441089e496c5b341cb845e1d1c466884922a613b43dc81650d12147c1bb813d061e063432c8789271e1f3c2e6924f057a0afc3ca81cb054d0bae3a3822f069a1a240b282eb16c22394645434d9656291463441fda8461d1c1b789d9044e1cbc39b8337027a27a427684f3134e294419c837f042608541b18161112a0ca2076c3eb01ee050407686ed0e5e3ad4197806513da1f141b085fd008e1cd43e48cf318e632cc64a868902ca09ec174940f0fae1f4441987dd28120d34902834b1a121c5468881fd275e0bac67e47c98cbe1cfc62e86890d5621fc3e7940f05d232023e2c32f0bfa17e41bb873506e21f146598b73134a33cc6398227027a44c429280d102ca06343c487cf10561d8ca079409035606bc1738d091a220d7422c91c309d51f161bb873f065e17f42f8865f0f8a2ca44828b590d1244c42928b410d56221c43f88330f9e1e9ca04940f0d9e2d941738b6908b249bc87493aa8f8b1cfc09e865f044e248462e47178d9e13d40d789c4861f04f435588810f920c3a376c04705ae28ea1f5c0ed0a7e3372179c419139903b61f581410a7e03dc39787170bf217f42fd80ed1d6a0cbc17983710dda1f142fe8e4728a11f1607b8a4d0bf617f42fc822f008e019439a865f0f3e13b427884c70f8a0e3c0108553275a0bfc33c894528d225623e2c555151232ec62d8893193d1bb607b853f02820fac38b85f90bfa17ec4f680ec85e703dc29f87170bf217f42fd80ed0e5e3ad4197804700ca1cd42f8836113da2d4ca368747045e147c1bb865f0f3e0bcc3448165115a23343559081082e1ee4429887f00c21bb2179c8f516460bcc2aa479f8cbe1d1c3cf42f389da) (ReplayFast.packedGroup 6 0x5a419c8e9326fe42420b4cc7f13663172031c089001a072c2fe830b19be1cbc03385f10e6e05a45ac8b13120624041bb81fd16520ce40bc837f06be0854194889500c626bc5b24063866e1a1c0b3806283fb0cdc2fe8b591202240c2f8923482d3003466f8337011200340e5830b0bfa299466f873f045a1cbc03385f10e6e05a409e865f259a07f419c837f06be085419482e7112a0c343e687c70ffe1f6c1fc92690746492464641fd811200340e5830b0bfa299466f873f00ce08b40b4813d0cbe4b3406881fd18d60c84269881310221e3486289eb01e2063a190c44f098d05a639f822d0e5e1cd409e865f259a1c5c6758ced01a2319419c837f21220d7c10982e7112a05a4644430b80ce17f468c8b7319e60cdc292830b027a0cdc639816501d60d7c64a430b99e614945b9872f027a1cdc19c817906fe0d7c10a8c95065203ac44a81670b0634220e5c00d00ce03dc52c8a5b13ae1cfc19b813d0cbe089c38b92cd149e292c0e58a1306be23920e5c227027a1cbc39a833906fe42441af821305ce22544668169a3c613b4273400d811217f403381cb061600340b4832108422b22190c7430e5e17f439a85f10e6e0ea4537865f13de0c841fb884707b60cbc199886b06fe299c1af8213042a29a419486d1112a1bcc2758a7287ef197c06587430be227bc42488451106203c9c18ec107f229c434483a314ce0ce4924892b21210ea63a1872f0e6a17c439b90fb108a203c32f879923fa0ea406583f707b61ca4197833306fe0d7c109821515662a94194889509d50ea61af8ab082d302242fe878314890036185872f00ce02242fe860d0e6a17c439b8a7b15da2a8c56d89370e8e0ddc06489ef0642003442283db065e0ccc3ed837f02d22ab2006c74711d623b439787350be21cdc4f78321108a0f6c3ed800d155a0ce41bf816986be084c10a8abb06520b9c44a90b309d62b82006c74713de211440783f91092220c190851f0d124d443d386ab0af616dc32d86610f4a1e8c42c92e307520f3c8e780a3014200343b2816911190c2e07b89b8839702242fe822f0396214c3a3892f0616108419b891b16890c2e3a3822f0e5e019c04485fd0e6a17c439b9455109221143e58883101e1f2419b865f15ea490418580cb06420fe41ed83a30d620ce41bf835f042608543cf832909da13c444a84e924922d8a358c22f28aa211440787471092220c19b865f24822c943cf946d09e22c8c3588b268617197c9208b2116ae0ce484882e7061524be4298747039608bc3978067011217f439a85f10e6e24dca2a892f108a2d743ed8321066e0f6c596833906fe0d7c109821516720ca41738895216613ac5b649378842330a497c8530e8e072c19b943092570d7c44a4853839602242fe8ce70f06510c5a846b1889e134a0e5c0f7039629043e489ce8c33225492441cb845e1cbc03380f70e6e276c530892f027a072c197904506fe0d7c10a91d70d61134e2f883f907ee0e8c1ed892884ab013c12a408980ce0dac07b80670e6a1cbc39b808906720dfc1af836d044a084c10a832905ce22544298619138227143a384d3147203d453b8ab70f322baa30cc619125624dc16d8b77166e2dbc32f86d123fe13b427884e716d524de5898b19066e1e7c27684f109ce2c42495d21916e9186649b89b5027a18646488d1723c61c5c27684e7125526d616d8337027a26d46208c0f0cbe4db493449b5866e1d142159430926f276409e89b5192e24dc68d49b585b61d242158c130f32311a429c853138226b44da89c3138a197c36884fb23fd214e4df86b110a6297c3e48a56937f276c4ee89d7066e1e7c27684f109ce2752429c6b10e8a0cdc09e885309da139c4df8a5b0e2e293a4dfc88f09e62952466ca290f92288a429c9e914b6478c51146b1944e298449786b0811303dc03385f106be0db4466808910a627441ba8689066626fc53b8ab715d60ba4368873f138d26fe19982db13d9214e4298c5f05b62c1c60487c91805214e2f88375066a1a244df89c916ee2cdc39f82e90da2503c3e887d30fba214c104834e93930cd44d98c9915ea32424d9c13d02ca0cd44d949bf866a0b6c4df8b1915ea2c4a4dfc2db066a03440b28335182a04f44d9c2e9035a03aca07872126521f42044c9c1011228ac63a408993660b6c0444937926e478a4d9c1650662304c58b8c4705d204f493480eb0fbe1c9492848cd8be2411450b88cd137e26cc4d689b513861d141ba868905d21b444e3d2690fbe1f743e98855041a4ed2466ca17208a233450a89c91432284a472ca5b1446275c4728a04919b059450b8689208a2a5c4e389dd13963b0417488cc952f03441138165172e28a250bc9c1142e276c5138a61044e04f4174892f23c5299606580c9185d27b65328aa3152e27b454a4a8790fe3b0253cc7fb1e55294e113921494a316ec2f24a4d8d123b02524c23128a9186619b87470c312866117874712360c5c50c4a4580ce0dac53c87430f320d7c55c4783884233021d7c783075d290e159806689a71d1c51c8a77156e2bac0d684fb0da2134c92e4a3985b610ac5328a970f322a8a515c2db180d28869768ba6826b04d42314a1f946a28aa508c04f27dd283e01980809407197c3318a4893f308c44fc4a01a0ea3b024fcc747084e4d7a4f6c6891d8206b436882e91136))) (q (q (ReplayFast.packedGroup 6 0x15495684a51b32190c5518aa5806e0202551c56b1b3a0f2c6c983d71a46150495684a51b32190c31f93cb00aa0de4292851f01ce03645518d6f0c362a94412881b08612a962908523089a111408e812108ce48e46a84aa38a8e147411a8223006e46a2321c51f0342069c25d84b91aa2362c23986a519f515a607a8d6e89ff1484291863f08d613fc9cd844489ff148428f86ef08d613fa223c09300450656047834d032a042c507442f8c2e35ba1cfc5210a4611bc31f839f10850f76011810b20c50e7e87a84448707149429085b307b903ce2928523070501b604383de8007000c01fc51f1941000e001842f1b41000e0018d61007234cc1eb83cd1b9e36b42b4858720a2003c01f83c11a9612940798dc7073e01b42339102873f15a4292851f104a206c218860d0b5a12dc881403980720e7a07cc1cd0a0101b629085230242111a004c7f51075000e0018da1073a000c24a8da0800b08f408b40038a4a1484291851f008203e46a5842f1546373c2ae806d1a66360430d842d1032206c3ac87f510461fac1ca8003000a00241ef8dad1b720e2c02a8093004604ac0948dc71b12190c2264aa384e601b4699442f87a60f442178d3281f301b469980f907a210be1398dce81f301b4699802f0a4a147c6c080f5085e206c13987eb23b6373a036c02b01f22a8c552806d0096359c292851f085e206c3f5936b04ce373a552c5250a3e1db440e842e81f303e46c04aa387ae0f4c6e790571b410ab6156922c953b009c0364a978afa012c3f492d920a6489a544c0450aee092a50fca1f1942108464d4a7b8cd219bc38c45dd8bba45f253ac5ff137d29c604e931c94b3017c52c4a6f8d221b2a534c0652091299e00992fa80af015c1304a659e923d3c1e78e0a94bf3ab474f83cf078e37846808e9694b316441df4453871e114c89b4a4586b6488a4c7c5ff20f22914168498d8c9e0be2328c651131e198c4d546518cca197c4c6464d8ca2193439d4a578d2a1cec32884b49497333432f8cca948b036c14c47758f821dd2521c227045226e251cc04520a128ae32386450e751b063609472945308a405281d482ab15d433f414d829a055489b4a278d1e1a342aa4a238ea244ec34686690d952866110841287c34c5c84383e0942f1d4c75a4a13845a48924edc74913b528161f4841493db1d2c38949db846210ac29a4073846a10cc06c811700e610cc06c904b0bfa419c3a686370c7242ec2c392af0a4d01ce21980d927a501c6259805d07810006039800100e1141e23c908f11ca141a4ecc58d0e751eee9db85ac8e2b222c16a86090e2906e60a78149226e088c0dc91948c3f17d430f87bb058d18863a2862093af05c40d4498b93163bf24eacf751f1211dc76449d18a9616b2487c90f0045272e2a58058912322447bb8f9308f63b2a4e4c5410a92179a1cec0430739271e39a872b0c65271639a872b138218ca330c745084a19824e1c7350e5618da4e0c5a30b4e430a4dfc5ab0ea218e24dec04d0c2615642bd83cf25cd26d671f821720f11e1e3a4822b0f0d26be8b28e7693173b9c1e38ef0926f343468b84f516dd1aae72a86ab1f720f147e0406b805201aa02dc12d00b50b1616c82c4836713bc0d9453f8c4614fa497c335281d117634a845c92571b7c54449218db651aa2e1c69d279d0e1e2e190be85df0e1c177491b88024e8a41ac22f106924064c9899b0886262a20cc9012072106465f491580aa4e8a481c5650bd1240681c8cdc91db15bc94048eb89fe239641f87ec919b4dc43f4489191223b4423a8ec6912311e423b8f7c911b189408d48758dda0caa1d4c7490751215608d93cd0f8b1bb43e248538b12100430548139bb60f5474348119bbe0f1c6f147b587aa0f2480a44d389a6328a3bcc7790f69203e82691328fff3b6c772846f1dbd1f763ee847b08e23f423eecfbd08e63eda3e6c7cd1be237dc2378dfc8f9b1f3423d84711c991f3671d84731c691f2e00992fe8ebb1d747ba87cb1c2d1d763ae87cb078a38623aec75d1c351f2e1e683d31ee51f1e3e38e1b1f160f547ba47c78f8e0f441eb8e168f8f38741e98f788f471e8c70e8e19078e385a3d1d0d9079e0f547b94799898e12fc0b984b48f073ed471583d51f95031620380c48ed7205c015876a8ecb01340258f22826b195409a475d87923dfa38bcf651ece0f2470a43f78e2e0fdc7bc83c51f011c5e7ba8f7f078e3e2a358c91503511aae72a83d107963eca09fc13f044e19d619a89208cc3501c2cc933c8c431664310465b9e0611bc77545b7835e13cc9c44583896a1312269c41f19350fe673b86a51cf50fde1e583d11ee50f6e1e48ea086a31d241a843a990ea14ba08ac21504420452190c4c708a61312186c48d25410c2e3448333040b1d1c3ae41fd8e8e4f749c1400d8e5e437400641cba76a08141a741698cba13dc8ff400d80ce0dac33a800c81ef12a40bf408985d208443f0926880c73a2c0788e2a801b02242fe80f700ce00340318ae5137a29d456b8a9d14ca08a4292837706be2b9c53a87350e5e17c439b8ab5035a1b440b48aa906720dfc8ec8213042a22441949115112a13b42738a7282d31b4439f868905d221543ee926880c7003466f8337169a019c0448063082e24740e580f5001a0c2c52185fd19be1cfc11680f7027a197c966835f19a2) (ReplayFast.packedGroup 6 0xc021841119d633a4679844f0a164c92208c7610a3e331c25c84b7082e06541cd80430aee010c91e84c700060e6c28f873509c6142c67040438736010c0ca85250a421474291851f082e340c6768cf9082212e425b8cad15be343c26690670e5e1cd42fe800d0f7635f2001c0030a42147c3b0848d19f212dc32f8d0e899b147c290852519da085c06c8a4f085201a468684cd065e38fa246c7610006149428f848d19d212dc32f8cf0891b105c0ca839b0ec212342bbc40d07161b1a246c19507361d8437580430006148428e872f0e6a17f42bb84b7089e1eec2718db51b8612341ee8d9d14a20f8c6e6481f88b21c6240dc5210a46333a36fc6630cca339a363c40d20ce12941dc821d07d213aa267c4ab0e7510be494840c87d31b7c37185548737065451c8195071a1d8428f839b0086000c20b842f103e133c292851f197a148466a83e90ec20e6c1c681950006147420b84a508b613842278459198e1c6440d84750826356c6a2821701b21b1c8e08d2c903f149428f8cbd0a42335440f84a508b6113c22c8cc715b6206c23a803b1ab5207e28f84cf899e331c23784751b81133e28f84b9096e12745678cdf02720cdc267442f80060e341cd87610a4a147c65e852119aa0f9c6cd881f1b3e1bbc67086db0e261d342178cdc903f149428f8cbd0a4233540ca851d056a2b2240dc47b08f2366a267c7250406083438d84ce903336a41e28d9c8ff312946a944458ac611121cdc39b0ec3148c28f8cd08ad30cdc266c7250406083438d908489771cdc20384b4886312b4204822287370e6c1d043cd87a634ba1cdc42d00060654218839b09b60e3428e83cd08ce124425c84b709760f743b087ef099a15a42cd881a8ad3000c1e6846709760f743b087ef0922010c2b4839a899b010c0ca8003082e13342b4d08f1ab913362d684cd0b3615a225dc3cd096e12e421684db09aa10c41c68043032a105c6e1859b097616b426685698b0e1fe225dc38d0b36207a1e6c42d07d2000c0ca804308620e6c26d84d5071a14742bb847b08de35646e183cd1b8a20640fa803b0a3612ec3a6856890330e3428f859b0a3a105c6a188190bfa35e439d80f5054a1d3451d8bcb0a36208606c91129033147c28e84bb194200d41e98d2a8bb33f6c65043cd871a14742cd908d0bca1c14555873b080e12d40b9913c873710b41cd8003032a010c26a881926ae36642398d511b3a119c26d8431071a147428f841707d2166c25d80350076348c65083cd1fb6364c86a84070bb2131a25dc38d0b3605ec25a8587080e17642d6439b9032119c26e84db09aa10c4021819500060e6c6ce8d9908e63544216838d0a3a17f498a84bb033e216c204859b0f31207e28e881b8bfa1d5439d48198aee142c25b88188b3716142cd48198a3e337c001865f19c11fe650c90588ad317f428e93b70ad1166e34a85548aef147c6634569a33e1552218c3a107ce10b6292851f19790e86290851f19a9047651a8a1e80870e8402187f9000615dc57285210a4615a469d859b1b2a10b440c88230862366431f83dd089a119c239811d252a3542218c4a515c510b6572859b1b2a024c30885250a3e10b421883d701ce348c01981f90179166e57286110a4a147428f8383156220143fa83d7103621846918431261a015401981f901ce0a7404080bb034a06641a645698742000c2bb8ae50c22156c292851f0ad210b440d882110c6217c2cd85390ba60a946b7459ba48a35ba2b4c3a1000615dc57286110ab6149428f83d71a4609bc55c8d8b0d4a166c42f88210ad210c21d0cad700872acc2bb86110006149428f80430742119c24a847f1ab637041ee8825103610b418383d71b1a09bc69643a1956606541cd40438aee184400181950a4a147c02183d7085a207c42092990c85010e0ca800315ba119c23c83a120aa010c68f4add800615dc30886ef0c8621044338ae695671fe4001857715ca148c28f8d9b09fe366440ec4a519a11fe62bb8ae50c22149428f8ab3103a1fe46c9481d8aee1844559881d0006149428f842d1032206c3ac886315ba369c3778ae78a6e0a745444ab3903a000c2bb8ae5032a0f2c1eb8d931b4e349427f8ab3074120765728195103a0f2c1eb8d931a4a12341d0481d95ca20741868d92903b15dc30885250a3e1fe607987f9103a10b2572c3d1007d2b8e290852309aa333a570c03d01752b761e580f295b71c642068413012603840114ad98b7e155256bc19526ad2aa6017806d10060e522dccd43155234f468e854b255d022e2928521011616e41f245778aee00fa564c5e90bda17f43a686db0e761a5498f4abb8a9217a22bbc19500060f441eb8a391b3e15dc6914ab98afa2ade1328d62956b0c1c6c54577a66e3544183826f1b1506562bb819480130e0c0048642956711fc6d24ab18a4a147c1c1842d10362012556c12902b906560018195007d2aae290851f0a1e3352036c5250a4201b2554cd431a6a466469e4aa3890e448a321c5210a3e4c2a222c46f072e43d41eec5210a4618fc22241958a8e155c2a085210a3a148c2b5864307a60f441e28d2f1b524f2c1bc8055255a12946e1846f0c7e11143b087ef15522a8c06c8399211e00940178d5d1a8e06541ee4aa98342069c6ae83071b1d2a8e04080250731190e2b585411b3a0f2c1eb8d931a46)) (q (ReplayFast.packedGroup 6 0x127431c8651082e2cb447f8a73105e253445689a4965f18244bac9750bfe10dc3d844238846238c1b6897893130ba44848021002a23bc0ab8165027a0cc40758ec491c7151c47144238c122624488896b11f20b7406584230be61e124c4c60906be25444b588f9084648344b948ff86be41ec4c4890511ee23d427881cb11fe241c8f9821324a9262627a84fb1332256c4a391f30396084c92a89a289fb2cbc27e84fb13112cbe47d84f712092cb67578e4f01e23e4a595c1450cca2bba304c60907160e340718414888f0e2c1c78446965317f42064b2788da11a46f84b25837647ca4c3c38b071e05940b389869647038c8354987928249244c34b21867a1a4c1948215217916862a0854b0b42133a58ec23b0eaa0cec1bf4b1b8e76137c58d46fd8e0a1bf439d4b1b8c9a118a072c40301c92c6637f92d2962f2fbc5f88bad03962e6a58ac0d90866045a589c4fb0456437a588c58d0d224ab2587c4df09392c362fe8914960f16ec2de873a960b15049684adb8bfe2b6a581c72d06fd29dea1c814514ed2c062a192c48cdf29141bd873a8cd319a4337855495fb085c1694afb8856483203ac0f500e92bd61988c0695e70aa48884aed8e1e0552575c2e91da50a0615082bd0b6a4e84005828095cf21e401791cc95cb12649f24ae3805e2b7e2ae857d26592b7631a80670bda2b6e3a6863895b34ec40614ad78bfe0032564c72d0e6e18e255cc0d705a92ace06c85fd0866419a558c0470c65167e1ea859f26d504d626a813494334b8488549d78476275a40cc59914311f067ec88191d251ece3d987c105c50b8630982a514961ecc3e082e08897009c22543ed8b8e136c1f64aab8a9615142d644dd89ba077c28a4a87a60e0fec828800f00224ae41df4a5184ae0b5230cc6192121293e2a1854f0cfd292e15e928a947311d49df4a1f89aa41721a5c23b06952246294919e8403119c0ad8890820715b49aa40fd81fa08040814a198e921094a2049c5884243ea4dec7551d69226e37f89c490c715741ea92da903f15042a5867e90330a8c7a347ff85b617d43a489db08564cf23bec2290ef91ee63ee87fe8dbf1b7c525471991ae008a379c5bf07d91b1e2d285a90aa9184639984b48bb3173c66b45778ac215742b190308ae715442a385e48ad315242a185ac8a3b1a4c19444cfa26218ca25dc0f1015112362da85d6889f2d1c66684fb198d112e07889bc888f1afc3cc4413a39a205a208c12108e618fc22541cb86660ba434486d103962a1a207c7550c65072e3e787db0395102e27d822b23fd102610a837e880f19cc3358554879b44c431c41bf838606fa1e5c033088d071693c85ac8007000c2164075a3ca1bca001c003038a1aec1d084070e5e1cac3928203041a1c6c291851f082e33442088075094a104c06c83cb0cee1d342ec43cb8a46147c6688075094a000c2b983ca80eb147c20b871b041a080c3928003038a1cb4395872f080e0e8435d852319a210444b9840f098e102c1f3817308124aa41dc8ca10aaa159c1e6807509763f6a208c65909724ebc2084431866e0342203c51f091a071439580030c92101c9d684e7043610c410e851f0d764aa42638ca1089e12ee3a6867a889f154c2a2854b0b5a3f6c03a83cc8863148c28f8cd1000619ac32c87250406083438d851f097210465a68acf19be0cdca3244078006123c291851f080e3342207c40d0aee419a203c1c500061924397872b0e5a147420b840b0aee419c26e87030d76101c28d440b8736104a203c4310466131a0e2c51f080e000c0e2848f198d071628f852119aa1d8420b840b038a1294208440b8ec2103c10e840b0c221ccc25384e6881f0f9c3b084070006105c38c844f0e6a191c1c680030a3e105c2aa85730ace103c6638ca119ba19cc1e68cdf097201842cc8569159d113e203851f198e1d8428e8417089e139c10d84bb099d18c63238649275911366e284711b3d101e291851f19a2101c1d0440f8ada159c31843cd889a0f346ce4407881e105c20386110d8e10341f3838d0d3214740018a2b08ce000c28f92a90aaa0f2e2b383ca8d8f1ccc25885768c230364110851d082e1cec308838b0772000c28f841707d215b42b386310bb1184625a84df08190f2e1e58ca0881f101c06c85fd0a3e1762203c3a1082e1c6423380030a3a147c20784a50956101c8338ca125521ee435f88191b3a28ac36386311b3e184466e48198a3a0f446e184690e76136c6e447b98006119c3dc867a880f119c1d0840f094a000c20b8735080e4c440e2870f0a3511361e883d71a45103e001851f082e103c2098ca12552113435f83ca8f731b6c28e873a899f133c20947198c0a0ee4209444d800617f420387b9079720641e883cb1b25048e29085231b2a366469d8123089a417c03646c7871a15b456c41bf837e008a2bbc21d081213aa285c33516b51336940811a8007147c001848d8a423352217c40d081e1cdc1cdc2210969065610e84ea800710b41cd8003085e0e3c0ca881f0ec110be291851f082e20742064003885a0e6c0ca84170ec210bc1c586c707361cd49888417085a1d8421784ab07160714021873509da000c0ca87210412080c28f8b4d19021c6432b82e703b2226c3cb4411881a103c39a91d4838b138c272873523d1010e0e2917e80070e6c29285230a3e) (ReplayFast.packedGroup 6 0x55c47185b707120e3c24e84ed111e04f411386d30672225c0688946912f252c909835f12b91b4e772865f134516de1c6838f112e23a41b589a3120e1d0c11784fb027a454c42390c50b6e20e436948978cbe0cdc470836b1196102c36886cf112d06de46081b711c602244988089119e1f241b588f2836f238c2a985470cf20e241c5838f097222ec460873f0cbe02244968931124a0714920872914c6221c4798417109a05440db852c917722ec460c089126922ee2a98021066602240578922916b154c2a385510a9a0e2c1c786870d12237492488d0915b029497441c58a8e15340e2489d83a6258a44cc50d1649111e1c5838f0d0e1a24223450b8b32142a44bc38d071e22ea444c38b071e24fc924897a90a325242cc893a8fc7102c8ff822f1195103620688d88faf471c1b847a1886a10fc3cbc0d908291e2e4cc804312b517ce2f985f512fe1824498478185b60224467834712691d8e16d808912591b4e4ae80431339087e10f873a8d9b1a4c193451980861462328c57b0b3d0fd62b0881686e7158415185d32126205a12ad3df00dd07562c0825483a70e2c1c68b288113022447f86d3047a495400a802103a6055c2a988e306be0bf4304854707120e2c1c7867903aa260c48389ab12ba23a41b981ad044e04f483d894b05d2485419881651daa13b424e85250aa6151c33c838d0ca23bdc1fa91de83ab005401081d302ae238c1af81d50d9a41ec1d746cd8ca2154c2a3867906be0e2c1c786cd12be2554469873f028a0cdc11392cd115a49244ab46cd8aa600841af82fd20f61b344ba88ee8d9b06b4113813d1db20ba44a0894d0da21cfc59541d583a6235c2a985470cf2005401081d302ae0e241c7849d09da238c1af833703aa42ac030907b075e04f4456818f035a1e2c1f9d0c5241d0ebe47b8909039623d20eac0150042074c0ab8389071e127427688e3013e0abc8b3873711f20cdc1c5838f1132058c0b384b512dd074e47180d721ba45dc39782af22cd06ae1988bea81130224065c8ff11f102be1af82fd01f502261f988b909da18241c5838f04521b4c057835f011206ac0ea907b127e24e429280cb027a0dcc0d686d103a61e5c3ce8763112e058c0b391151286252c34884b483ab41ec4a641ab811202bc1af88b90c1200842a9831105fe06040e481ab130a257c29289888357254411484ed24290226057835f1172182404480cb130a254c46c83470356072c4c14089815e0d7c45c8089035641ec46841ab8aa6008417e893d01f708ec19d817116060ca205dc33b02e2422a044c60901760d7c1c6838f011206ac0d781ad12b2234c275872b21b902ee28f852512fd02261af82290c1202ec428888901120d1c07d816302d60ebc0ea83470396268c4e2898281f722241ba82110fae1f8407d83af92be25741998a4c81f727844d583331eb902261ba822911de234c04485530a8e15442a6838b071e058c0b588dd096a1a440e588e881770dd41af82290c121e840b1816b0fc6075407d80bb13c2234a05dc38b071e437405d899083ab0e2c1c788ef132e02ec86e40fb81f623644698421241903ee1c5838f24f2437444e872d096a48344ab40bb8e5a12d2057c91103aa22e405281c9003e005405d822909da182483d927901f602bc4c288d912c61d0c213806914ba081c1d740fb92fe251c47086cd0196006c1c48015071602044b3841d00d2377407d8ddf078e1e046f1878d0b56064419a89a2815f08a405780cb24f20294276838d071e10843a190fb075e211c862915d270a22d403488bb91be010c46948b5871a0e3c4a7804312c902be93c907b0eaa151c2a8894d134a23bc21085ed0bfe44fc329859513561d1c19a80ae83ab22e405281c9003e005405d84ed0c12151c2a885e703aa0b7473c85cf12f1075605281c9071a0e3c4c089a903aa266c021837083ab08a40d781d5218a211c9c389a08da70db447146cd87160e3c0b28167088f251c924899088471d1c29643f388461b3422383f3163a0e2c1c7924909890fce45986d30d9a231c34488c30e8e182445d85250aa600841c5838d06de15cc45488c109e64fcc1b188b505d2495c7cf83f31f451b4e46486cd118e151c00a86d3117f0d7c12546d39166072c45a46cd868a111c46185ff003e154471f8217046e451c4548653137e1b342e682b1082e2c4c45f82988d9b0e341c786cd09c6230436986cf116a22fe1b188c8888f182422388c727522b6c45e88c5116e166445d841b00360e2400a838b087a401471883a5010212e445f4adb918a22dc2cc88bb08360e241c7843d203a3f9c234901e888f182456d88bd118a22ec45b841b118610f422384f909de22a459288c0888f0e241c5838f1fca406c80183c708de407c81086b7088d2b6e4628609117622dc20d838b071a0e3c25b88bf074a263c454843d20063ff480088c3099613ec46093251191263e11b9254884723fc21149758396234247fc547002a0dac1254423803e005405e8422915b24e4469895d01a2257a44ec421085626022b9c38d071e4c921a8c5f306a1108e304842312ea15cc3048547003e15442f485ed06c60a644c79147042e38fc135843715b515ce211836d165e0ac483d85530042151c1c48015071e15cc2ff875524f2451c44e8157043a085c8f992551c7e19e4197826b04d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249404082db1c2905ae20b81d90c1a0f1421e860905fe07643048749003e02bc350801b071200541c5838d071e0d140519255042a085c11d8237082a020439b8717096a07fc16d87630f02248c0b5918e83ff07643a488a7116607fc45442ff83b2007c05783890716242c45780c905b61ffc4ed82310b2a212c2f7834502020bfc1e78fb283b3151c00a824b074e06041bb81d9003e006c00a83af129205941e28081118a01a413d8417134240241b689a8878b498405743af815e0d1404480af0b56076400d854d04c209dc05783a703020bba1d3c1d9015e006c2a68015011209841a2926124aa08ec47380810b5609da1bbc96906ee49e446a437792d202240ec801b0a9a098405785ab002a06041a29261010209da13dc01f015e0e241c58e310d92389c13d8e2883b302bc19e81d886d3007c1c4838b1f660f4c7df42ff803e0e2c1e483d51f8107660578693002a0764051891f222206ba051c35f014509ee1e28e2a83b30bfc04480af24c20da413d838b071e492400f80af071216ac4738993126623144b48167045a032416b8a1300d21e3c7138e290bde07621b4c0af053a1d4c349801522221b2a17fc0af04f60bbe00d801504fb4984040401f815e0d1c057926105fe0224177827d003e154c00d85470aa20e242a680150716233c47388a7010217d4214836928f60db41b587a311de232c470859509f61e1a1b4c2ff003e239c13e80af24c2229c2148089119e0da4469877d058a0e9a1b4c2ff003e239c13e80af24c2229c2148089119e03242fa82ef06c60d84477878511950bfe19780af0ea63ad4177827d00360e2400a838b24f216ac04087a285df007c19780af0d42154c00d85470aa2153400a80890ea63ad41a388a70102233c3c082d711ce51ec2d5835f04ee028c81f427d803e235413dc347015d06be3a885ab0d95007e00f832f035d09561c5838d082e106c21287d912fd03ee052827b1ccd007e04480fb003d06de1ea8f5481f703ec051c0af0aa6008417e8b20803f03ec19783310036153413080210aa60bfc00f8551053600540c08081127206dc459893b12460da412a877f218a23d40d6822d114a06040108389002a0e2c1c6838f02ae04f46f5920f1bd237d46fb8df31bde073c13e8b270996013c05182ee86d3151c2a8836f046e25341b58e3f121a179c4a4827b0b9e384212ac0c9045a06040108389002a0e2c47a8157027a37ac6f48df11be60af40ecc3c50201074e349832a835f285c05740fb8a8e005445f40bb80560952057c0bb015e23e205dc1d301760da44a840af83b206bc4b980af01f625b20e9c51112ee0ebc4b9897903a6076605d838d071e2544021897083a725dc0e9851109ee108c42488830e8e13242a98547015e19dc4bb838907160e3c3cc868312c2144c35385950941074e057896d03a6146420b81d90a5a154c2a380af0cee0ddc1f883c5015e0e2c1c6838f097e10bc4b1437787160e3c1bb847508de402a1bbc38b071e4034234901083a725cc1bb8979081a2c940ec852d082e154c2a380af0cee25dc1c4838b071a0e3c27b9011225640a41f881390886074c3ec842f120210ac45c444389fa110c4be437786ee14c227ec38b130a25fc44484fd11b2258c1e283d31de606847214531815e144a0ecc0bb071a0e3c0ec8977075e105c2a98547015e19dc1c4838b071a0e3c8328fef12e2110c4b5842f12dd146605d80af071a0e3c28c89508a5b154c2a380af0cee25dc1c4838d0a5a0ebc7f1452d8aa6151c0578677071a10341c58fff078a258227ec6890a5910364bb83af8cba25e21bbc0bb071a0e3c0ecc04312a106ce010801b003e0054487416986de057a07dd13912ed02ee20686d102d207641a48977015e154c01080bb120a23ec27e865d05fa0ebc07d87e2817725cc05d8b25081a02bc4bb838b071e25b44b881b312de49242b940bb881a07644bb80af07160e341c7896d12e6144c9888733017649241bb853081770e341c780af03b2144c98880210b6e02ec05784c28b6f25dc2068573839624f2298c0210036007c00a838b071e492425a893d02e61c64296c3350a6105a60ec840d0da205a2206c1d912f105a64bb80af12e625e44b6822b02d10766206838f0a4e23e4206857309da25dc28889730e8e08ac8968847218a0762288c0af12d9142e3a2850a897312bc34f444786da030a206c97112e602bc206896d12ee02bc2a980210a8e0e2400a838f06de145433e815f282d1036277896c86ef1a2449e41c59e0211bc77341b7927601a445940d1845e4fea065c74f1d6902be471836d12f2238c06584b901a206dc4ca868b015e252a0dbc4b90d0e1a24057894281a3238c0db80cb097203443a185530a8e19e44bb865f06ee221c426840d082e111c0e289ef13b6109c44e8968838b0e241c588b7038a298a223c41707160e343ec8510881b1d0c1c4838f0a5a43ec276849d02a202bc1af83ae86ef197c76086a7065e0ccc11d8e3f10a202be2a98021015d03461bb89a31322111c4b3873f0cbe148c2db80d110fe1a9c2cc840c8b6f17cc206d279134103461c6838f0f4e49ec367878a819706dc47185b7019623a447088b51d82221c426887f0e7e0ddc1c5838d0a3e1ca4465889911be1b3c27887a70a5a17c42fb84170819032e06585530a8e19e400a80210392) (ReplayFast.packedGroup 6 0x235e46882dd26ed216e0bf8222846708cc42d48c18bbe1d340a386f9118123562ae932c91a3012c2be802b0aba2342469d2d3279523463d4859d05ae2e1a467c5652641232e1da88c98332069411148c78b7a1f72462cabb0b59230e14e85ea9183162c22148bf8252008a45ec8bd028605144d648bd937604f44e9441d883a279a45dc1bf09cd22e61f484e29017074c19585850b59107620e880b176d107653e841d17a51eee25b84b50e5a1ccc39b86370f75202e2108bba8d9f04b4111456f803a1b3a0e0c64f05f506f60e081bd00450fde1fb89150f8d1336266863510164a9408d44cda6b215bc2664875842e4612371c7510b5644fa0dcc25306724ecc39690f710e905ce2c3837880fb05cc11981b910b606a403e868a832b0f9c371819508290fce1f98846916f0d4c44a48b58e76017448d445f890e117a459c63f089122be02683cf030e00a403748a98ac64512453c1db0445196e32d88a71e0a11d477448a788d211ac777465b8cb63c1a452c6ff0bd9227604c822291371a4ca17440b8da2102a322cbb51836328a10cc6770432191432386270c5e1cea10cc9d10ced017610c805c8cd3086433441478432051a0d9c2190365226610c898c912f086480c488984322c1a43fc21916351bf610c86fc8cdf0864337463b843218ea428c21914ad213610c939e8f7708643dd41b9843206e21a6c2190699193610c864c9067086451540578432015a418c2192775206610c8e328dbb086436e464f8432193a2a6c2190a9904be10c812e8a6f086429b4815843241da36cc2190db1162e10c858a8d73086435c480f843242323f1c21921611f7610c906e8997086426547d98432418a39dc2190e75088e10c82228f67086432693f68f4f08640ed90188a53086402e83be86831d6c971433fa6e6150c87842ff86820cfc2624219a68214a410c9255068613120d8c1b105fd1e9624785128f37003c8f6478f83ee47723c5c491277114f63fa88230a791e1e07893e089df1e1c27b84ef19b51e1e66684f119891a3e9c08acc83fb08bc19b81fc89eb13cc6708cd509ea2d32279c4f316a613c45a544f389e613ec66d468d8d1e1a3439b85dd0ca51e1626d8b0e8f03247429683cd0c6e168c2ee4449824211c4224477f8666206207fc23101fd017602e8fdc8efb1a2c0fd4763813a172c14b40e181c2008a398c0b1016a12f2394c42b0462434238cc29f0f664a2a0b8c27513790336398872f044640d40b884bd27620982047c08f01991b5630c8a590b851b4e39b872f0d9519a62c489d8802b005433445a1802a1682367c01523e91b2600a889a8d8f00543634407802a101a1e5c01507950fa600a83e88b3700542cd44cf802a133a0dfc015037d0f3600a83cc829b00540a646a7802a4332345c01523511a1e00a89c08d0b00545114681802a289a0dcc0150371182600a91828bef005453d45dd802a17722f9c015101d17c600a91ac8b8b005441945b7802a46aa2b9c01510610a9e00a82a68aab00549c64553802a49aa144c0150511154600a9194829700540a5454d802a42d22a3c015221914de00a91c0816f005405b4531802a44ea296c0152261146600a910e8a23005485344fd802a430a265c01520d905d600a8174897b0054826417b802a05ea250c0150d01008e00a8022888700542aa442f940e310a214c6ef0a6d108e34287a486cb1cd431c430f84560d92166c2cd061d106e2ff8a50881b158c51c44098eaa428a19dc33b13ad0fc60018d56878b000c6bb43af8006365a1d3c0031a510e960018dbc872f000c6c3438f800635aa1c6c0031a810e2e0018dbe8713000c6d74377800636ea1b4c015226d0d963a18912862f0cdc18b432d845650f2192c33128150c3e2e2830e85ff0dd43cd42efa2321b5213ec0d920cd09ee438921a84ab1d0c29a41ff842e0dfa0ecc327064a1cb420441c581b24a8a0d9c6b30d761cea0b5c09322e1051e312862d145502be6598b4109ea32b2051c42b13cd02260188121028e0e5a010c4eb09ca1b6c28d401f802a19ac33982888037158c1cb40158a8e005400d829d0495006e4b0801b03b2109412a401b92c2022400f80af00420e241c5838f05de09ec00d93b9014607140b581a70d561afc3ee401b81122584177827b015e006c00a84bd04f9028e044896105de09ec051801f07120e2c46d81a704e61aaa051c961011202bc00d80150302028c177827d04f5028e00a8181004202244b081ff014605740ec838b071a106c21481b30fb225aa0d9c01f015e006c1c4801507160e3c04088bd036638c2051c1d90146095621482551185028e05784b7132206040ec801f003600541c5838d05de09ec04087d912fe0e9440a80a31f7d07fe4b0808903b2007c0578749084a08bc29a88490f1a0bbc13d81ff031e490c5f584b7027a058c0b380af0aa600844a1891711fa1a4c196836505f90bbe00f80af07120e2c0308e310d920da41e48fb4838b007c0578389071e3be476e86c3038903463a480d083671afc36487b8811302244b9416b85de02ba051c341128d0226051806102d6076405783c5116e02244ed8925108a17d416d87ff019243242ca82c7068a469a051c16b03660f1405141ff83b21d2400f918d2346050c4c340a3882e076400f80af00360054044834524aa0dac051823b03fe)) (q (ReplayFast.packedGroup 6 0x11f4021461588ca247a303c7cb174d180e8f884368aaf3a5474c83cf1bb905361b885170dce45ec487407d80fa17fc0a6919722be114e88c8436887711dc32d43418cb611ec89542ef842e08749a642a18b7a0a46370844284b332cc12c8cb8851f224434c844284b32b1c5c08c58829b01f42ff829d081e15c40a68363269105362ff814d081d06d6987849d094e13120a6c571264504de0e58cb080fb0a74303807d05220a3c544843b20f6251c4c7823706c20dbc13b806704b609641698137029a21d485788131261053614e806705a6036c99f814d0aa206d485787c0826f0a7403382d301b6088410e8a89007a4d6c87b81f306d2155c2a2938b05f242bc09b856f036a243422982ef059224041508f3f1c123cf41a08f428adf3d1c1508fd888770a4406b916711c24f22164c1b7054223da148c03704ca0b44032824a851f01f4303829d20f6251c13b825b04b20a4492a8213042e0b4c03286d30a8e0a3c87c837085230a4414e8a892232019c169821d042e036c1bf8ae10e5a1cac3a7837106ba42b41f5889714b221d40a5879885234ffc8b3428f80ce180c00a86d280fb0a74147836100fa00dc132856e80fb0a74147898f06c20dbc1658a891246445c033907b0c0e42ac148827704b20b2444b893100fa236c4458934859715d45809346853303c43b54291853a0a3c1b0892321562a244c7836f20f6098c8f8856f0b2e004414c8549077e24c421e8e30851f41ec303829d151210ec14791f104ee00dc3e6824b0ade085c06b80df0a8215d41a9925515f22a941df843d206e068449986ab13160c1c531428f88760a74544907b0c0e0934132825b0f0e2be4147933f0aea092c0088a45052243741a3823b03521d3c0b1837907d60b2c40988f7054a255c1808dd91cfe0f5474042cb9226247446c86890666280418e429185960b2414e8615215e1a843a9873b10661a0434891270522222c8358371087a19c445e89590ca10a3e14e907b087609943c38af904b62a24303828f127243741a3823b03521ac43a7837908ce0dc41a988c3054a23dc499c913123a0ccc4a748c3929224cc46149398c2a42bc3a98a6f0d964c3c445846712760a9447b89390662247249dc93b129310fc71846158e0e204c49e428f853a41ec21d826504b21e1c57c82cb05922a2430380412336234414785570a86119c87e837d003a049c095872d0e660a641b1889714de44f444584e70c2a0a9447b8939123a0cc4480cfc31f7638bc1a08fd48c2b240449d895f14be1bbc68982dd0c2a277452d916114a924ee49c891d06622522480ce9b1bca3ac495d83411d45225e8579027102624ca3c3c2cb053a1e1a147d0dd04760a3c3a7837086fb010487e8897003a0df4522873a91a3056c11d88308f0f42ac01e8ad888770a74544860704de098c1bd8345068647c403391f715720b5457c80db148a1e1c99f843b0d3638c4884895c8f0f0a741a2806704c60b5406d866f148a2ae457c834323ee47c41bd826f151241ec30382bb12b60a9434d88f7127a2344020919b0ade15042a283630d3e24cc24f893a8ecb1d943c348d1920225546fd88d11dd9256e14e834500ce098c16a80db148a2ae457c834323ee47c41bd826f1512181c4ad869b12ba10dc718495f9d4a3a741e48de692bb24f44808e611ba2234472e495b853a019c16a80db148a2be48f88a89008215bc1b1869b087a40dc71889331d5525664ac82dd014a2d3a4acca3d105626e2328ce611ba2397c3288e5c92af39846e883d51cb9204e40982a51e6d230e74e8de71d66230c75249559cc20a947844953946e0b746644951807a4f42240c48125dd15be125854300ca15bc14c494fa04e1c1c1828f99054a39f2491c92321ed240672b82a51d6d1f3601b82651202092a3dcc65b0f9a061c3dc494d825e447a4a5c7090e7525267438e8f1bb63a24461c57706811c1e72d82a51dc5181e14e85710496004499d88c30e0e251c3038afd06fd251e131834500ce0b424a1ce87053e3cf24a0cf43053e3a3a49fce5b053e3afa34dc669077d1a5e34d869708850a3e1478359097a088a49ec939027a2d0c16e89cc927729e480b4939936e0b745614935a0d610f2499c9130cbe2362498c913123a23640e58c7d05ba286a496c1bf09d10d0602687e725b61fac16e83408cfb20cc33e4835906a38da492c321026d248e2a19390923f1274261491d98aa0b7450549179122131248ac01d02fd244e51882dd1969244625784c4921f1cec1ae864f0d3d06d648681b5148e0b7467f41b594060b740da490d8cca198c53082dd1a35242e1ac809925ed24264cf940c917b22f416e943914ee2b2a483c6ff0e0e1cea482c7070bd5240603282d491ff15c42f6438580960e1247ec4ab0d3d23ee6ed8e8707923a2247cc5c3098923de7fb8fdf1c720f1c72041b794ca23dc0db8e0c91ef0f1c1e48e0e8daf17b436b84428b070c842c148f58d4e1312479c6810d9523be0cb819f0445236e8338a591c61204e4098e8e91af222437e85ec91a3235c16c88d08c0f181c46d48e98da6194a473c64f0646222422148e38a2e146c1f492908043008428a48e180ca43c2415c82b030e302a46fc3ab05a12376255873a83df1ccc39586ca83c707bc0f1822291b71cdc397806500ce16ec5ca80150d95236651982dd196d) (ReplayFast.packedGroup 6 0xed44db82d71531230e278879e90570a741da80c08cdf0244337433f8aca0cfa337cb830cdd20664708ca0876b206402d83b504e61ee240cc05b102309c44de47e38ace20cc33c47c58e1a1c4437f875e8dcb0eb40e246e18ad6466a0ebd0c703ad1b1e0cb81c48d4f4ecc87b45e780b6169c87b408f8ca200ec04745338aca23121dac05b06fb15ac87b43578dc21b9436342918e761f8c14842d991f60a94164cfbb1c5e0f247e141b9a45a242c069822280fb1d34164873a80b701f440c805b053a09bc01b911111d20d5a05fc6390e760444488822280fb02fc1a380bf00fa0df492a821500b60d1421c82d904ca2a940e981b9066213a21bed261017d0d5614e91b4867f22242f342d9817e49841da429f81621a9a05fc05b00fa0a7440c833f017e01fc217834321ba1cb43a787cd04ca49fc27493630666197c2ba9026817f01f405f842f0872016c19f8533154a0cdc0dcc05b00aa06e403e829d1512204414f41b980fa27f41aa41ab86662a5205fc29d00b64d8c2a082650a660cfc03d8eb50e5a1cf403084c50b86236c20b80bf1fae06ac68a88f115d106ae20b807d0f8902fe02d833f00f614cc75a872d053a4d8c2a088db082e099426285c30e7a018403e82d9017e30fc55081ab180d02fe02d82650a6613142e1833f00f6206475a872d053a4d8c2a088db082e0b641be81b90b3202fa1bec07d10562a620dcc05b067e01ec29988191d6a1cb414e93630a82236c084841704ca13142e185750a86019c03e881328c20d840dc837d0b3225544618301060e3eba46dc4c5047a4f0c0a080050a56154c9e583210969230e74782a51fa919fe190855285df1724177433f9032016c03e8033067e01fc217834321ba1cb43a787cd0cbe19fc19984e904ca49fa1aac07d06a90cfe1da833f019614ce137805a876b016c019829d1bf20ed4507853310290cfe02d829d00ee042c082833f06e2226e05888f4867f0a7402d93630a8a09bc75a872b067e0994082810b0b8a0d74111812d11f20bea415c05b00c201f44158bf90266307219fc29d00fa0cfa373c6e71745206614e91b500b50a7e4a18941078e3a2414f8f3e8f0f241475a475f836a1cea34ac74d0c6519fe14e867f26b615ba33fd07301220d8414945578ada051c33f42bf8ada2c042f341c5869a030a032c8332451016e02d81c500fa0a742ab87510c6601941a2852d0da6192c1258277001e2c8415f455780b6071414e835780ce103a175c0171229071614e81c500b6176c3aa86ff0bbe1c343af80670e7649e446d829d00ce016c3aa8916859319a41e086950a61071602d875500fa0a74175862505920d1414e807d00b61d541758625038a0b2696982c8838b033c2b8932306ae0ce402d829d05d6105c93c81c500fa0adc2ab8c1705ae282c5168a31170226da1abc29d25a6016c3aa82eb0c4a0ce41ad873b0ae217b42a788fc85930dfc13b82c90ae2084c11b932306ae0dc21adc5bd11fd0bbe1ad8294838b071402d829d1135071602d88c3046a071403e829d056e046c37693cd111a4f2420b862d1032034c156869b151215c43c382ef0aae092c2f688d7002616f418f835d137a498493c833904b204de4708c7b026e314a470cc4f157a2e04652431f863e070246cc17b09890bae3aa919714d20baa34dc69b16320efa461c05b053a226c02d88c302364f3414e807d111a18b42b8824b0022004c15689bd24c249e419c81c111b21bfc39d891711b714c434c84c491b30dc496982a185420d72461c29d00b60adc44dc40f24c2019a1b2c72b06c91bd60e582dd85ba289416b8c1085bb0b7416c89fa8c2b18549f943c3866e1c1a02dc07d00b61bd41e1481385260a540088543049513a6a0d84e88f9b3bfc16e82d914111f163e682d90f8a2a6a3e6ccdd15a22e0462f47c597f62e04611405b80b61ee608d93cd047a1f1230ac013222110e621c82dd05b226c219dc33b0c291d7e1a288f28c2b10e409e942089d3285416b8c0486770b7416c8ffa859309dc2b892d68373204c41581b9196a2b0c5c08c5483730b6454c8bf9062e307205fc0bf0ebe3ac205fc29f054a3d6a02dc29d0592016c19c803d26b637e40dc80c114ce4fe405f823703e6024c8a890f706fe0d3419d85450e5605f4274861486af0dfc10a83570e760c8c1ae41b98ea6226a02dc2c900fa0a7411e803d26b6454487b82b70f5e0ce412981b904be150c396872b0e9e09749b9805b06c202c40fc81f30aaa05d43289101112a1f34568849d0f7233223e6c07d05b21f3454d405b8f5e030c1b8834d00b60d72164d1510591225e279893685930a7444b8f53053a00f444b8df927a203042f580bf046e0d844c7834d21ee24c42a082c9095a017244bc03d053a08f444b836f21ee150403287cb0186154c049834d02320de420a843480bb01741e04897853a00f43d7823d00fa43dc2a0805704ee0d0c44b86510a864dcc2f583790592328c16c8c16912f43dc2a2829d24c200f43d7823d075a04641a6855301860d840f982f9124920ae60c82d9195d204e58482d91685071e328834d038d20460078017236e092a3e6c82b1f890c7e191831f04ed1f062c580568f0f1c44177447f88fe4a823b5c7011295194608781070445155e0db829f07b50d5e399835706510f6e2ab881107aa0f6a021c51b0a2e))) (q (q (ReplayFast.packedGroup 6 0x29e38686d280e70444084822280b346d413b400184c60002012c28f0e75000693c8271067201cc00080250e9a029c20b8433019e0d141aa823d0d920164067874d0c4a4cd438687110ebd029e9cb811a804b01cc00080bf082e10cc0678025068a1d5411e8355014e01662078ab10bf61e8c02c81370225029e1a280cf0c4a4dd49698571056e4cd42f6932321d60d6c39d93cd0b7e05340da4025846a02fc03980011fda105c21980cf068a1d541b08355102600942078ab10bf60b743d14025846a072406780010c1a039c9698571056e0b7412583db0f4606dc0128085014e1dd417240bf8c6a01cc15b811a80e708f419c8061065e000403984170866042493080bf06de0d545428bcb02662e4c5cf8af1027a064a099c133179d0d565418bbf171e2e045dd40bf80f601dc030832f000202fc1b8835508120f5c5f78b9b15fe10c45f8440982c61714111435595262a345488355266102fe1b080bf0d16088c0b18b1707af48dc8048bf6817f29fc5498a9103962a02039c3d70c6a01cc9ac80010812465a039c63500f601dc559915b00e64b4c05f43d7a4c201ec08b8b150282000426683d70813011c1fb8bb487af2b2431a86390e9a4b4c2a993cb0b050f0e05880b500450ed65e78bcb150a46c45e3436589ae144a1acc6db0e750d5691d8a8c822b06a4398811482ff1cec43f864d0f0a05fa1a9c56d0ced0cee175822285bb016429481e102250b3640a885a853f20cc33b42958d32164a13acf8f04d73b241828f5e84b300ec41842018f0608041eb83d31f71080671383d11c5905fe2e386e882e3172414a4137923622ac294410b9cee39bc1e38e70817f0414085904b15664ab414f915a800b1bfc2de85ec8003498493c800102e24e5c00082b7053a00140008171007a1ebc32880bf138e26f487b8545067204dc05888d8817f000401e829d017e05c43d79273019e043c20b805b0e9a18cc39a88b50f4626f419c881882e3000401e829d0b4e092a057c4f3015d02fe14e8005000205c44de810d0c6a4d641b28105021601ec03b805b0f5e0ce48cb85bb0bfa0fdc05f85ed0a8a226c09bc7cb0fad02fe2fd829d0f5e088c9ac805b0e1a1c441b782010f961ce464e80bf02fd000693c8001000a016c14e826b02364f3444684170c5618b499b8571019e1f142f685bd11121314255869d0f46092c12c8013063e0d7409b426b86aa00020dccad5155e072c55340bf8e2214c4228849c80030014073860d00b606e408d8433019e204493988a104d606048bb80d504ea098c05f82cb059a00041ea8f2f1cde0a8c7bd4001a5ca0002166c55d0ab23dea165c05b114509d68bb80d501a609dc8c38a590082052c2a8904f0f3109ae40892730372046c0678417279a016c4de823d0eaa103c19c8735116a09a63d18818837309bc4de40bf8af215f42bd83bf1e21019e02d8f2d1ede0a8c7364005853a0014033857121e10016033829d000a42ac376823d0371001614e806704d626f42e0827504d23fb475e80050b820a7475e82ef121618b431280be84d701fc11c91770dda035c0dc406780ce3fb42ff89bd04d6103a033c29d137a0ce40338b8326e619bc94987b10a92153c1ac84b90ca1019e4de823d053a204420782cd04de1bb202dc2dd0596016c033829d068e14ca16ec2dd00ce016c133829d0596159446f82dd00ce4cdc02d8267053a09c41658565076a10e42999255131e085440584e910560cec198893e85bb019c02d829d0596233a16cc5a30c4618ac2b28443023a16fc83342cba4f2016c138805b0b561314033862906fe084c2f385a30c46159414e82d90596110a16cd3370b56168c31186290aca176c2df80cf11c6236a16bc59b0f310b2e4528890854b1d545d9406780ce0d1c14e82cb1512016c03382dd0b52099c92a8217053a0a949a2918a854b016c03386bf05ba099c8f883b505ae40dc21e90d30b52495410b82d50a8e1cd439b82cf131e0a748cd827306a60d8c32b824b001e446c16c845508fa0a9475490071c961d947f442a5853a0a9492684f31d4d0b661da851b117a3bec7808ee708ea254a06dc2d505a218ec06d8a448597016c1e1806780b609c414e806705ba0b5c1da805b0ad609cc133919b05aa47c4168821701be21d483d837f0e9e1a9c54490af0e0e446c16c82cb06c224f2165c29d00b615ac1258013076a42bc8cd82cb05ee253a16ec05b04e6102416b83b5053a0b741a3843924aa085402d85a9068a263c133919b03a613a419d83310e0d102616e805b078716a487b42dd80b609c416b83b5053a0b7486e874f0f9a1cac3968409085e016c2b58267233645ac89284e907860d8437a43c380b615ac1da87cd085e0a7412583710cbe0ccc008902707d62c048b142dd85ae0ed421c8409085e0a7402d856b04ce466c1e1836f06c21f3440982dd0cbe0cdc0e5856f09d20fac0ec43c3876a10e419d83c28813016c138805b04ce1a9a16bc2d700b60ed420488e104d6180a470c2d700b6099c4da42d780b609cc93c82d700b609c42f3c2371c7d0b5e067805b04ce0a7413885ab0b4e466c26285c300ce1d542f385a311c21c1c16b82d9118b12ac148873b0d920dc216bc3b5118a04f458482d7139923861da904505ae06ae0d5833715e906ae0d58aa0896312c439d48db86e21f8c0da8290918b) (ReplayFast.packedGroup 6 0x920e1c1c30ba50a9e5e783371509047e08f87b51fc20f3c7fc42a5894e1cea151ca3b014a2d32002c43900090a8604a889c852704a44264291895619ba0bfc3bb077a1524982414d87aa235207dd4530c650016002827680c70ee426040058b5609dc00282b5000a018c148835f05521a9c12293b31c7e085c10a8213044a0db447c85a320f21d541b58595053a000482281ab098e131414986270fc60a8421b80fb0e760fa428b86b500d2053425a817f0829053620b83a3094a0f6424e880102721e4c0c5816518ba318c1968b1e81f7131c23384c500024114306859b0b5e1ad403482a501f61b3c0a6417f8642413c0bf42a1898e119c00090450c1a1ad40348e1f1c0a385c1ca8dd685271314263875506d600044e187b10f0241f4006845105ee0a9c51a8f8909ce386c0348a72852300141b6835f11f20d6a002c00504ed019e73b83d51bad00162d193b30eaa26d471f85e704260014311824b0022004c15684c50b8602fc0e082a106e100160028e3f042a4ecc3aa829300c6000426384c50b86092c822800f00260a8c03380690522011c31b841707e90a966e982bd1ba90a466ff8e1306262e420a6ce01057a382a07dce03057a3842033ca7f06662a42002d3b30526016c47c80670c561d7400284c480cf016c0338e3f042a084c9d9919b0bce26d43aa85a30526018c00084c7098a092c82281ab001e004c15182a50bfa053440982cb00d2016c55780fb14d905363aa829106c61ccc3f1814d06b90a9621b83bf0eb90a8e17d81c10caa17f431393a30f75053630182ef029a1d7a149c27700c60a4c5418bbf066a13142e18b8e85270a4c1518e3f042e08542f386290c4618ac000805b098a0a9442882d9221239ca152c4c50aca00162558005101d0a8e2f3800125d50a4e03185a300ce0a4c317862705462a0c19b8bbe85474ecc031800100b613144da8e3f0bce466c10a8217054a0b2c4628851088610dc20a83e70592061c1518ece859326dc5628ac1157e22b453542a39d760a8c72c42a58c060bbc39d84ab0d310a4e9d984c7098a092c00787551c7e18dc83e82150a5a4e8c204406780020a92031c27700ce0ad4033862b06fa018c00082c90526016c4f342939eca0a4c70a42c980ce18ac1be80630002279402d8f651c2a3c3c73684c70056012c23383930fe61dc454e429387a63da2033c00100ce18d4a2e840e80cf1d541bf8217046e085410986d90c4e019c14e836d06be1f8c37484c7098a119c9d985a30552000421b85c31132105c30682e50dea0d041fd88510592110c34582928683183420a88e3094a0a4c7e78fbb1e3638bc7488fc71fa63e64017838485270a4c2148e271e320d0479e442990f21b3c3f685b510ca3d042148f468527376c7438e6900560a4a37acf651ede39b41ca8f2c8dd30acc033c6d90c4e105c3aa837f042e41e411b8001098a170c060806707eb2f3c5e58a8506322e421a0c0f10681019e24f805b00ce0bbc46e8f651c2a3c3c7b787171ece23341fa46d98eaa000431b907d023a2b5c7b446cf805e491a1cac02f052716d492341c3a1260e520a6c14d0a2e010c0e18292829b010c0b8814c88af115c9d646cb846208ac4d6434d869a02f235ecb47014a28da35ad105154d163652c858c826304c417d46b3a3761052354c001086d1a6620a84368d170f9c28b4063a1fe018c7b446778d2e0caa2c6c5c307764e9c2c6832a8cdf1cec334869e864f1a5c19341d183a22b4232dcac30b9e2b1a32bc57d0b3d11960098464883f123c28d4251a0a609421a8c41f06a105160a2814314d907c63a4874119f907960f881e5044507b60df84ea83c307b40f08222886715048a0415d8fb205720dbc1b70cb611e421942df8f860b7a31dc77b0fe60e62098c1310d9d18263a586ca86b31d3c1ac46038ec60d7c95e460193be20ca0c7c13d031d14a62948031005e39622e4ccdd19ca223c5a745c7960222c2269d0cb147a108465f44198832134a13ed333255a181413e45c5949e22c219ec7530d260cf22e0c9b915a210ac56744f98d7a13e22ddc74b11e5169e1fd92b92795168688c9117164515be76484791f1d154602a891a81472f340518bca89a7134c650445588aa22e2299c6b30d76222445845318a961192294ce6f005a3b1a289c541157513f634b860889f31ad44448406867b0cf44d3408988e20222279c02f26c113a602d929e85bf016c16f42e380b60b8a266c2ab12a112e61158f34832b18040ca445d8562242a209c02b08250dce2da837288770a8c50c404780b6011a21cc75510ed05d60ba832885cb0b94650443388da10ec7f7442f8caa4fac44a440988a21eea0dcc1b915a500562d585e30029000600089bc87b74c5c8d0909687af1d44365435b994a31e465381cb189d0d5666f8ce118ba072c6404341857a1c6217bc2f708ba0be20c9c73f0cbe1aa2000c001056609c41a2826f03260d0c2628755047a046c219800102260914123855308ba133a172cca718f2483459d42dd96a2339c9068c84851f026414d41b7a2560d0441b865a83270ad4000414da876145a09bc44f09ee13e45a94001800226f2099c6870e7502fe2ef874d0a6213f444840a78b56029c00a80bf00b100563a68014814f1d3431c80a70c69005693985a111d21b6400a40bf8e9a177c2ed88c111e5)) (q (ReplayFast.packedGroup 6 0xdf47d885771f5e02a471282651ec63c5c02d86130afa036c56f859d10b221747a5905310ca001c1409097057602da06dc3d1078e3ea47d0810d213201540408df908062322054ca891f3a01ac74282b71f620df42c98fae80d72a247ce827d1f3600bc08f82730ad61b841338e2504963b6478b80111ec6016c02380f100d61db43bb80a92582021c79d8fa50b960a5c19380db05aa2ae443a9044823f3ebc13e8f9b023e098471291b504ca3d8c7d881d900b6011c309840f173a0ccc5f9426195123e742ae802f04fa3e6c1ea82611db2061c14c8f6284c32a247ce933707a63ec208fc539068e09f43a9811f21122bda08fc27d0da63ebc5448f9d1f36072408f8ed904c238947b191b5081e3ec430993da84c30f540c38a82823f09f43a98a6f03de2a2402093370f3643f489e851924c2049c1dc8fab13da139c130811f015d14e602d8f6284fb033c13e8f6304de38941388faf056e3a14078805b1f3a0f5430282b513c909f629c85f304de38941ea827c8be709bc7128fb104e23ebc2ac85f31f3a098c5448f631e2e184c2be804b0f52491415e885f1e761dbc15592c71d0917ce7d882711f5e09bc712859380560f4a29cc2711f5d0f4e0a68f6284fb033c7ce414d87aa184c2ac805b029a14e40e140b79f4a1d8c79d400f8f36014400783d303ce205200ec59504ee01dc01b80790a82152493085f30b8613f433b8697003a050405b827d008e164a302c26f0119180e2e192610be700047eb409b8136232a2e9c031005e398a288c73b036646e428845c596fa391221ac271086907a60f48a6705f9168e5bf8bcd05b6279a06ac0d50445166e47283988b1f03844774125824a19422c4c6c3213d123694d91a10919161611086b28adf01e421f45558c56240a2a3c69323a1150e1a280148a33120c94244b1884a034215fc70d057d0b5e2c0804f05ad12be000945c886b099c139800487c31aa421a42198d7e08621d6c42713e50a565918415043a085c11086110f8102fe14a80be870b0a541f4435983e60e4a16fc74705bd0c865c88bcf17a2072c5d2408d800202343dc423984722ed2046c08d00f207cc159860685bf1d245f942d7a6720af416f87aa811b09c4046413b8e4604ea12cc5830aa503162c480c484732f2c2128bcc83a3009426241c799ce173c67141c580f200040e8419b9f5a4a1c81541159cea0f847c2408d81720adc04640f780021062046c0b9007a01e48a8808d01ee023c24e823d24aa19fc08c40f7811a02e48a882b3007a01e4083810f022a1274097925506721ebc07b8651016205be0bd813180f2131207bd23301ee0712046c08d017243dc2a282b3007a07e41b8823d06721b940838131018602443738516811b02e48a882b3007a0234894938f033612740b78107021e04bc1b7837b06c60d640e384a90f65066e05c82b3007a04540b7c3ad047a0dbc0e241158172043c03c9255098d0356254894c811b02e4159803d03f21c2438080c3011a42dc05c803d0566030c131889f0f5e43dc2a1915100f2000420b810f0ca2495419c82eb095e1cec023885304d103360668ec6817308f4272408fa4c201e4263407f8d7e096203cc07f011e035403c8519068602e40a49032811f023c0cd81150962035208ac0d500020e149e440b981aa08e408a408f81aa15540208149011e0c840b783c2811f03540a4814f0172023c19040b981aa02e419042618cd20f0212ccaab252d06661af82e481ab08e492a825901b2035c06a80d30442066403f8079047200041a181a9097e010412388bf209e42441308277223615a416b426184c229642c7879884b3066403f82b322e9087e2cc86ac833301fc1a3851900f208e41a1819902324c0443a419986861464083807904720964358416d8e061bec10f415397da16645f74151855a12d203cc07f00f2146405a815101620d0c2f940cd9d9a0f546f640798a8e0acc03c81530a8e08e436340798a8e0acc11c8547019a01e40cc40cd8686151c899816d02de02dc06643cb80021e1a066c343224a21d411c8547007a092c35390dd0a8203320ccc199038909f608683cb04f9151e03f85198472139600088548963041c0f04457839a14221ddca4307762d32228cbcf17962a145c08b90887327d402d8e2317e50cee5428bcf172250345e5429f89ae0a92148c5bd0522222214dc56d053d0a3e28f85230a4a33aa04ac29b051e025419d442984be239a204c7450e822de21d1c70b0b89029e4a283a2802b005405342958c0a0a521fac50d08ad0f6624c9472863f1cb418f41c7821e071a10cc56704310f4e10987a6829b00ac0a643cf877614d21dec05b171627dc16d8bf486bb120c1ae43bb845e1b2a1b4c3690a8e0b4a16cc48705b109fe2b78f8883d309fc0fd41dd83d2077440a43b980263d5a1d1d2ed07950e5625684c480cf019c7374249a23209221adc71501be038c1de42f58a320bd41ca424986b629642a08248872b0da416742d98c9a0b621c9cba7144204940938650870b036421a435d894a11821add11914b214644e582ce86833dd47c58e1b0cae3c4a196c76726110c862a9917481c3037407042f79fb640ec651429587720a520f5c1eb03be088a177c5850df90b6655184d709620b2a13dc27b0fa90b2e3269120855b1cb415642c983761392156c7330e6e) (ReplayFast.packedGroup 6 0xfde0a1836d0289050e02d814306d60dbc930807900b62a145e88bc5179e0a9ca368bca8287498403c8af714da2d1c5a8836d16a619740ad867b028600720a2c1c900f2056c0a2823d07ee007492a86de87ef08f492a867a828b072409e814515950f46126887c870f178c93981338bc61d34099863286470e1c092417f87f605fa17ac64909010a360d1851881af17c412e80d685170de4405428586721142110c28505e9041619b8ce681af0a3414584fc81a71af45e24057820a4d6c046935b056600f42a980d7042e087487b83d10a82015c1fb80d3042e0884581817484430c8c930822100f2160a1fbc0d914b10f6e7b48f8f060e3b221e9cf8b0af63dfa1e8c10521e215ac3028276879b12bc21f416d8c924662010c48f26f20f842008021097e130444586bf0d761b0c2b78005255a152c97a863280430f842018401010a123c25284ad095605b40f2802082db05b498943c1891e12fc26083e10ade17f40d943bd8df61c0c2c543b98ada14b40d943ad894a4b7a1cdc0d309410e1656b840e86a3123c2c442ab807a0aac9294027804e12ea163c1a703a10abe11785cf06a1057603c804102b907d62fa82c6830b1e8c70a8f651ece3db49b5804d0af606120acc1f726f5030e04881f9055e030a093c7030a35049628d930f0ed5036e01d81f501b60564093812525d9036e0fa803b01b50d5e2ae892685f7152c17d433f8e6e161206ec0dd1409079e0f388a6863f1cdc18f42fb8a8a1152171c5b727990ac60cb8638855b271c3a687130cda133a13cc5fd04a3000408e41c380020ac42294171a07a110c12f82fa82a70ab419f414d832e465a07fc42724fa03fa05dcaa504ed02161fd83e0803b070c78680cf1dde00746fe8085029a3ae2042c251019e3bbc0e18f0d003a37f405d8f0b0ad60934042815307923bcc2c385ad1da20aa42c380470fba0d5c0b8859723e2446a128c0cf1dde070c786801d1bfa02ec785856b009602142b093e11da203c473182ab21e102ee025802b0ac24dac1ea857d0fd22b7c9f080bb0b3e414c307822d0cea4c22042cec304a23ae40678eef003a37f401581c31e1a1584768805b057a09e4779824905c6398c042928b01e21de2171ced100b60acc5bf4279879247243b3881684a300746fe81c31e1a033c777814d9da205341338f0a848f0fec9e541c3856a070c2b8815304ce0e1475c8ed1008e016c13c83cc83873c2c00e8dfd1da2016c0678eef056e398c078800b87aa157400541538c1a00746fe80391e1a3b4402d81531cc6009c07881971e1618d42ac844b1de605347778a8707b63bda005d3e10016104a0a9d151086a3b4401c8f0d003a37f47859151029a3bba01cc039056e398a01cc2b5003a37f400081971e163b4402d80f115124bc4777401d84e63c2c0e1803902a6070c76882731e160eb41378265048e3b941dc8ef300aa2a941288f010c36007430183c084a309cc76881531e160944309839a84a30eb4132826f038609cc7688153048e0ee47798055154a04242a882d501ce3c2c75c857d1dca0ef476182bd05c62a7c19882510f7d0ef61548152877309cc78583c707710eb60a98247038609cc78583ad07a20ee69408eee875b01e421f8f0082a70f4c0e18ed100b609cc7858265077201e41a390dd02a61cb43a7927f07ee47c41de83ad07f2166421c43f997e627cc5ce823106150eb602d861b07590fde20e843d1e010ee6132826f1dca0f4c768805b07720fdc547833d06622e721fbc26f04e60ee41e981c31da23c2c3098f0d11da3bbc1e38ef3162218242f543b984ca09bc1e98ed104e63c2c1dc8ee51da2016c5478bf3066a23e45ce43d3838609cc7858039800249e455280551de60f1c01c43cd85a2278a0e1ced10386011c02d8273079a2ef48da840e879b070c76882731e160ee630991b51e190e6e15a8f0c8387070c01cc0391ddd070e0e182b30ba5070e76882731e160ad478686130aba016c0e185b505523b0a1c2d3211d850d364949311082a1ccc1cd41998bc60dac20b819885df0e1401242018aca14fc2d682ef1609074650792b500a2014c0f141af819e07441b781ae83a31d3486e41af832e1d342f1834d035e074431c8001086e02fc2f18197069a06bc0e885df0bb6080419fc681098908062f186dd067d0746000860d0c4a17f402383f7023a3dd47398f8b15c63c4a0d7c263040218942ed85df035e1d3486e86c903a108062ed85df035e1d342f1819715ba080431c85fd07ed06be3408671035d08061a682010bbe176c3a685e3032e000400a83cd15ba19b4652837d07f108063a6819707721aac1008b0d0c710ee62f18001176a016c736837d86de44221a6c0010bc63d4a19fc90706e105ee0bd815085d707cc15980c085771afc33d414d8056053214cc72d0e661cdc288415989220562056c02f01590a062b289c9050216b214bc0790002196c54142818d8a1adc19f427d85d60a82130c883280507662b6811f0365065e0678434823f16f436b40db80f2067c0cb834c816f11ec45440a98ace4b72035c03503420bca003c007053a0ad415982a91f623a147b18f3b0b6a01ac712802701e24b043b9877b1e9621a452584e91e2e099c7d7406b800e0ad47d882a91e760acc7428f6304e63ebc17082651e2d001e5448f9d00d63a1401e82b721ee)))) (q (q (q (ReplayFast.packedGroup 6 0x183409b413f826603b41b6836b001a0d7c83d801d0c1a17fc3aa82b103861b8c09bc0df01e904ce1a1803881db0db4006835f20f606e456a8345159e03b400e40df801a41ec06f8c6118c604163e48b1e81bf441c06f8c8519ce2d44075c82f14a5037e0068b810b92105c051c5ff029901d63a4800d09a64884215861b23e20f44506401d8072003402d907b003a0dac4c7801f8146114200ec00d20f600e403a835f06da00743a981b901ea03ac006907b00ea0d7c00e875300720db40dc80f5220e007c269922123e2093448485c8803b01d41b6800d06be41ec01c801d0372037c07acc5d14762d3466f89b31901037e006907b00ea0d7c1b680df01d7283462f8c4918c62bec58f40df803a00e4006907b00ea0d7c1b681b905ee007e18c82dc803b01d41b6835f0072007400f8ad115aa2abc5368afb159d007e03a836d001a0d7c00e907b003e2c7c5a78b4d066205943a4842b231e0b9200fc07506da00341af801d20f6007c62f8c4918ba2bec631401f80ea0db4006835f003a41ec0b2801f190204f419882e901d6360c9008d4e803f01d41b6835f003a38f40b2807506da00341af801d06fe085c109801f0b4a16a4172843f0512246403480df096e0d6c91780f5059e09b41988e2a81eb175447182fb09ea0cc47e4401f82ca01d41b6800d06be00741bf821705ca246403480df003e507415482d281bf04f466481f1106901d6006907b0072016c5e68a8501462e445e58a8b15ed00e693c90dd0e9e0d1c006907b00f2016c01c835f06c22f3c5e680a317962e445e88af70dee1a2419990fb0c2644bc0c94039a1ba1d3c1a3800d20f6016c190800d21ba0a1c1b5872f0e5a08ec1a38245055212f416982d101be099412481a9209e052c958401d868e29044dc89cf143a290c09e801d2426478c50682e71641007627d8a3a801b007403a92790eaa000402d80f5001a279c0238bd10a860dbc57b8bcf054e04f401c840f0b2a1a1c5da873b0d0627e45e54039979e06bc2ef8bc502b6198c33e8038801b03d400e807500020dac00692550a860d142d5868d06be08945208b5319c20f5c64381ad020a17ec2fe85f91986101c210813707e614ba082c2b50ca500361b6800d003a3382006c0750eaa0034158836b01ea00740008133070a0e1c0cc8a4116a60414673813d24d904ce2ca87550562105c1b5813306da339a099c0010e8e0cdc72288490f1a220c3578683026629045a98ca700d2063a07ac01d00ea49e402d8ad506da2a1200ec07524f21d5402d801d01ea2a141b58a6d01da00341588417023b48341af8aae81db0dac53683450b561a341af83d701da2aba07ac01d0e861bac03a92790eaa000411780f5027e0dac0a083450b561a341af83d71662196436891ff2406113c08e866b0ce60f3c26788470b9a4d3a0a0c07501ea04fc1b5801d045e1d540068b510562197c19b841703fa1714102830b169216543418b1f070a0ce44d390910bc210a209fc07524f21d5402d804715ee0ac42f3898f082e0a1207ac05b00ea007407a813e823b01d43aa8001082e0ac42fe811c81eb04f427d9443097203d40eb413f8002279c1b589cf0f9228fc1a285ab0d1a0d7c1eb80ed1439007602d8bcb00ea49e43aa800106d62b3c5a683bb027a007492a83450b561a341af821507ae320483f813f0a3a0cf4173864b04be16c42ee84cf0ce6331a09fcc8118ba4a741988aea803b01d4006835f06d62d3493c86eb19be1cfc00083bb159e04f419b865f259a33443aa8c810396317419c90910526193c879801c8237072c2188b3081db1964205407581da046c09f8a3d0282339466e807506d62d3a03ac22909f601d4671834724aa0d14568821506be04f464191e314a60b9c28e8c5e80eb13ec3a182290cbe0d7c64186d1035a01d4906414186da046a09fc11b027e05041b68c28828304fc07689ff023605041b58b0a828305041af8c0c82832bec611413f823603b416d813f139e0d7c1b68a1d148228ec9068617061d04fe1b5811b81da016c2d140ed80b601e409f80ed02362bdc542836f131e2f445e782a706c22e940e58b910672094c396872b179605e4117879f09da13c45e493ad275e0fd4220889507860ed419484170281046e076836d06d62d4c930836d01da01e45a78b0b14da2d4420485f50cbe0cdc08d806116761664356888711021f94435835f16621b440e588930de22c7c5a486170672474c30c411b856649845a8865f00f229b411e93cd0dda046c295841706be2cc40e58b1f067216345a6861903fa2d22076c14501da0db403c8ad524c22b4c32f8acf06da01e456a835f08162aba076c14506da49840e4822701da339c671813d0e8220bc66f9153108e43141af8839190903b60a2836d01da33943e48cdc81db05143a2822706da03b4670813d0cbe0cdc9668cd102ce10c462e416786724244650835f05ce087c64092f924d103b63a2836d24c2072411e87c9020a04f418b8c630672094c396872b06be27a427684f501da12c465340ed82f2058c0b3832b065220b4669825f112a186427384e3077e15cc1fd80ec828b498403c805b179a05141fbcbd1150a2f3c3e48bca828b016c03c8a8524c22f3c3a782531722050e18b8bca827f01e402d814307ee2a145e68bc524c22f3c3a281450e9e094c5c88663027d) (ReplayFast.packedGroup 6 0x17409b80272542148c28f881d1b25009e37785210a3e4a846a8812b02ce141441d875902560134013416780824dba026c04d0a4a148c1d983b71b3a16041338d6280bb009402e80cf1b3d017609b8563004a05fc6d5818b1b8a12940c68db70292059c23384751abe44846e5845f0a96130426c819f00b9063625283fb051d062e012817f1b5604dc2b1846f029202146db417f804a062c6e6817f079206320bfc0250316373401781370ac62aa42228db71b8a05fc6e5840d0fd21d6404d818d84e634c20bfc5210a3e05fa0c5c02f026e158c01285210a3e0f1c09f8aa9088a11d46db8dc51b9605fe26a8cac81e703cc86d40f98a42147c26a8cd481e3124432682cb053e2a8a012c0cf004a021e0068d6e804f4ee46914025804a04dc2b180f9029211d4013806d801a35ea013c1370ac6009407c814908de2aa403682b50a46147c01383f11ab233440c584a51aba0f1c6a940278a4a148401280f9010e0f7c406877b026e158c0a4846f005e03c41bb83c500b6009c95583a7039201aa0a1c00d078903c609b8563004a03e40a4846f15520ad4078800d0316426c3128d7d1af20b641e38d7081f30adc03693371a6903c631687050bd500960128137056a0adc69f80cf1b2a01b46aa80f11b6612440a140f18a42147c20684750fd21fbc3ac882310820f742808db1039203c46d1809b00d6349a078c09708ea10343f4882307ba36c43759375233101b6012806d001a35ca036c137056e0ad401280cf031205fc2ad81790a46147c0b3806d08ce11cc23c8d991b36426c38886250c5a0d946b7873b00b6129c5f1406d831203c4404806c81e306240bf855b02ce210407c8d9b01e22034045818d1ad103c62ad8167108203e46cd80f1031b15c499340f18f6e156c0b3884101f2366c28f8d69213600046b7805b04820af46b182651a4603c44f840f98a42147c07c4189801a34e20bfc17902fe062c6a3417f831205fc6da818b8c5615942aa85130756231a0c4c47b08f236746cd85650c56080414086b70756241a0bfc17f0ac605220bfcd9d0c5615942aa83ab0b7a15a435c8ab482f30e341c483af0ac6059e23d8148829700346a64025856a0adc09b8025071a052c06783ae8297011c37580970e220e92023c5bf11fd009615a82b7008e15c401240978a42147c206847511d500962df85550bd217b469c8d7d004a348404b80cf1add025e00085bf0aaa35f41ea837c804b000431686250b7e148c28f88ed012e35bc37985a70db635c401283c71955011e15a85bf0ae2011c02d85230a3e17a42f6862d02961b6c0128be28297148428f8be6804f021c0369087004d05260368803277d04ce01282ef09b60fa426b859102650516252817e82871c446aa814183ee146a09fc3c7003603ce84e80f2827711d423d8d5a81371494291804d07920ec204bc097013504de0068d808267492414a405980d201648c4818a82370f34319843e820b0cbc2f340f580d208b4424884b0f1a17bc0c8820b00b103b656b82b081bf0db406f40eb802a032a06fc0cb00020052068c05b0b9e0ea202cc22d232100e60a4814f03be163a00fc2510831005619c8343068a0d8c00a8ad1154e2b4c5578acf0efe2af200ac01506c60dbc00f816506ea08f41a2832f00ea00e45a88c8519be04f40d682e90a3e037c18d871d069e1f7c3f0878d0f3a08440c481cf018e01848a6403980ea0cbc02c803880eb08bc1138b4c80b301645988b4d0efe2cea02cc745027a19d432c860480732d3c641813d05d2037c497401f86de0d1419c832f001a318462f8b1f044e3174627801d8cc21664212813a802b0d141a18339065e007c00a8a0d18c2317c5538c5d0856391442488470f1a43141b78b1f014a27aa00ac36f068600544dc834515a20ce400f800d14da03040528acf085610fc7394015868a0cbc0b2801506de2d4409e8ce319be4884068401586720d0c1a2801f002a28f400e836f169d00760528325035a0d8c6414015802a08b4113836f139d00563a2868902ca0cbc1b78363002a04f40c687890f221f3c443892f0d5e0ba42cc8c78802b273c2858b3a801b016c03a8015003a2e440068bcd02662a1401c834506de2f3c0a18af68073016c03a8039179e2f4400e8b9103962e9402c836115ed016601c807500b60fda01cc34500290036006824d032e007400a8075008e016c0999197068a105c19d400d8002007403a8047001a016c8f882d5042e04cc92a841d08a1007619c801580ea011c00680eb0a8e03ac03a800d003a16ac3718015049a016200ac0eb001a01d4023801d0b561b8c00a92d301da1a0c02d8039150a00044f3822d14ea105c5e88b9102ca2f2c3a1853510921f4c198831c81db07641eb401d81d6498400e40eb80b601d401c8a85008e00345e780eb003a2f3455c824d04ae2e449958bb481d7016c03a8bcf032e016c03a8039150a011c006907b232e2e445e584170631037e17483090fa101d6006907b06be04cc03a800106da49840dc836b01be03ac6728ce718c60c5c67040eba4c20db406f81b901d6312408d8c8481d749841b680ed01d63182076c7c90396317206fcb1f16a22cc40e58b5280eb04cc076836d06d600341af907b027e0d1409b814101ea037c03a82dd170204120a0ca41190e339c63189b316a504de099800d20f6)) (q (ReplayFast.packedGroup 6 0x4cfc1b38154806700249b390430066122c82e864b0252410c890842f0d3a05f41f083fd07fe21fc111819f0d7648f2019c5250a4249bc40d8cbb07f64922008d0430932287c0ac801107da008492483c080630624043802f078e03ca013c70b091e18a431186bf053500962de870b091e06cc1a94017837608dc0fd4009819e009c09b8017007200240128d3b1b3611e41758d50804b002401c8017004e04dc23a813b05d63512004c0310072005c004802b00ba0bac00b8009006200ac09b8033007a02cc411803b07ba009409b8051007e00346bf4051828600946e58dc1012e05146d9403d801200c401581370ac61fa41cc403b804a04dc6d3803f1b5500ce01281371ab600fc6af40098072005c0138025026e148428f8d3b1b3e366c37780091b2a024c019883b0a06072401e80bc806704dc0128d9f002e366c0048d95004e34ec01c8085026e208c1ee8d990eb2050c0128d9f002e366c0048d950062354401981451b2500ce29283b31b3a0c1c1388d8a806300e400b8143004e009409b85210a3e00c469d8d9f1b36348c37780330012365404985a7014e364c0e4850310761d640368ab6806700c469180171b36009c69d8039026e11e42358d5100663662018c039002e04dc01d803108ea11bc09d8d2d1b8200ce967806b00a601440f34031807600e400b80331a5a00c41758d5a810b07cc0b54031804a005c6e58143026e00c404b8db30126169c6d3813f04e63722019c03b004a04dc0428031007e34c40128137006200fc01c803304e63732019c033026e00c401f8025027e36ac02a8081034e0c1c6c84085807200ec175814a807704dc00b8027004a35246a28d1d08ea13fc321805d107600c43ac82651a6e01b42dc4039802e04dc048803b007202140458475004e00946a48d1d1a7209cc6a38613026e13fc321883d0b721d6c1ab408b8116050a042c143004e35140868d2c8077024403c8017004e00940428d3b1b3e366c6a8803b013602dc04f8d98816f04dc37781430a42147c1ee8827107e140c0e48392813f01e428c409b802e02440428143004e34ec6a88107021e119c0ae408580f2009c09b809f010a11d4237813b1a8a370401d8518810b00ac0a18137012e00fc6d980851b4e0f2404d909d003500fe2b1803e813f00946af80250286009c6a48d7f00b604dc6e584750076041c087806100f21484291809f1b8a0bcc24181db0f2a03545ed845917b1027e09b80251b9611d4015856325fa0f72048c137060e02440308017013e02346c540b38792026c84e80b6813f00a409b81390276158c03080250a420e643f487591046026c208809f011a364204fc1370ac60e643f788410286025c3218dc11b6606346d340918272005c0a18137007204ec018805d011704340068d2080bb04dc2b18027004a35246a2803f8b36190a01cc143004e34ec0868d22802f01740fc805d007a00e40a1805d01b6354409b8521002e11f46cc8411104e201c0618d6901163654159915a802f00e40a1805d026e00946cf855f0a361bac00b8079018202f414e8093012236546b4882901161fd443080f8802f050c28a851b0db61bac01c805d026e00946cf855f0a4a148401f8d950b66027c041801707ca07b43fa88610166030414e80f9a6361742059c5230a3e043c41680b31ade12a402d8be2813f146c223805c807f050c191805c807301740a180db00ba00fc01e8038807f017407c803f026e048c04f8d2707aa36d413382710d4d027e04f85230a3e0e0c04b839f19a2201423d87f71a3e356404d87f8824703e40a1803f07c2009409b85211abe36dc69883c907aa36ac6e684030802161c1bc81e3024601e4092847d1b8a1044413880701160aac6b64123804a04dc2908945251237142088827100e022c2668d6c81f3050c08692bf03a20b1c0d28e3e813f00ac0188d1e80bb009c69d805d1a6a009c0128d49006204dc23d80971a7e050c29080851a7a027c6a18411088a20941e487f71a3a01b41328d36813f148428f847d09aa33e204bd35d0705017601380251a92050c09b852100ba350c23783dd104a0f8c3fb8d3f012e347404d80851a79025e0fb81a122790176243805c8073024c15990a0804f009c09b8025071600e41bb809f074a1bbc04b83af01f20fc4244839c81f31bbc04b83af0a3e11e422b884110ce22141c782a91511027e0138137004a0e2c01c837708fa03e404f92a1075d027e01c837708fa027c1c88179026a0c141cb40f9804e04dc012838b00720ddc23e83f100bb04ac9de403980720ebc27f830d074900e6017839e804f04dc02e8087005e0e7c0af813700ba009c043802f0abe0e643f788410c861fa43ac8039031a03e46d3809b00da34b41328d64807300bc2af83990fde210432181490a3e00e46d94087819e021a026c5d9179100e623e8cc6804f119c09b805d0abe027c9be804d004e00e40b38d990c7e11cc6a8817f0246361409493bc82ff0f84290851f07fe0ff426e8ce119aa23bc293812482cf149407c8d9520b6016c6b74039809a009c09b805d0abe1494017839f08f6057c07c80391aaa416c02d8d4c82bf00346bc406d8a4a148c5084039804e00e40fb804105e500e61f08467025600e4020815e804f009c036404d8cca04da013c467026e11d42358479004e36648308d58804f) (ReplayFast.packedGroup 6 0x21943f78841027209d413f8f8d110a1bbc02e8f310a0e14241b788b7099212742774045808a2a24138801d053a0aa415a8f8b1e623e342ac848c81ab39cc01686c305ea3e1c09090e91f1211b49bc807f9f1215d47398f7500fe3e3442184f300ba1fa4798836f0a7a19e47c1863114e101fe7ba826f04c601fc1388f130c1a3e2c3e38ade818711c49508f74806304e401880bda1d23e2205bcf8f04e2029a059c2a91e61029e1838f68813f1d749648f7e80b70c047af405984de3da402c826f00b63da202cc26504de00dc04f80591f1204e4325911126b6040c1548e7300623e34798802d08760d2417e82f9025a074a04fc13907b600e41f5405b80b2192c2478aec80b30c1c7c7404d88fa016200ec6ef1f1a0ad48d9401180f20004137801100b6032c75a8a170e56027c322924d038a08bc0e38337003a131c2628337249a08bc2e48ce5275e230c026409f84de285c03c801100b6027c03d8f6f098a44447cb830706063b3c7b082650b8645ca008d26104de027c139800101ce029c0088bbb17de2fb42cc83371faa032c86b40a780f209bc75a872d150a01e4153800104720b7c03c823d019601dc03d8061231a13140b184510652029c1b881bd05e20e6c11140a7847a16dc1b0852b0da9027e1e58001013700542f5409782b60dbc15d409385524cfa018c0311ce50246764830706023e3c1f58f5e80af015c08c408b846a1df2043c2b5236645a42324085832e16b203fc2b5057d01b60cb80a880d7065c0d7869509460ab202ecb3b010a01744e7800100f22d3c036807f14d901765a68085010e01b4197806b163e2cec006874700ba08c421392651c7e29b4425821700d217bc08080c908362c2a043c06b163e2cec042800d169a1d1c118842724ca007407a8b4f163a29b2035c08714da49e40438a6d00d60212043cb3b010a0cd40b28b4d010a1d1c8c7807f139e00045a74085810a2d440488b1f011629b45a68087169e1d2450b89cf1e522cea048cb4d010e2d3c5a8800d24c241ec4e78b0b13b617d442290c9109e093419e408b868e2d42043c087168a17f45a68001139e08c45a8800d0a8649e40cb919716a629b420b874304aa2cec42580690bde04040648b0b20f63ca458f40878002273c043927914da01a459d40878002273c5a68421046200347ca85ef10962d3400089cf04622d442a1825516a502161a28b5080131a142ed85df0a9600242dd407f801a2d3403a801c80db2d3c59d800d169a01745368075066a198458f85f520f62c2a035cb3b00d601745a6406b96762d3c03c89cf001a2d34118801c80bb08ec1978079139e1d1c932884b10e238fc5a7859924ea2c2c199907b163d016623085c32159014e1de881e80a301040b48154807f07740ab403da1de3e3a01dc43500fd00e61b6864b0c2900c60e68ec88007000c30e402780060842012cf691d920f4c70d8f7f251e1ff49614021917e05d200bc11701b203da008c9f100f22a32004c6f90771000e001935b0011000e290851f19aa00440a180090042149428f8cbd0022005c0a180090e4a080c106871b0006121426b8cc70a36049c01285f7079a337c03c84d1159d009628f8523054a3342001c0030a4a147c65e852319a2004400b8143031224a43cb8025087d000e28f8ca10a4a32f42918cd1001a004400b81430312002400187270e36135426d83fd07f6492462e81b319be009466e843f0b32188403c886f04c22b3a012c51f001200041518bcb06da107a008c0170a3e2d340088189001a35ec0e68d4c802f0044290851f004a005c66a4025801200c438587a5001200c42b6842d028614343b083a30c5a051c2fe8027004a04ca018c1430012003401880211ae100c61d0850d0a1e1d8428f8cc7194200e400680310286002410c8d7c807300440a18087072200246af844d08b60eb410c8dab078e3732008c03d00720e840088143007e00ec8ac892100a2056c03c83cc80a30874292851f197a00243249199082900ee28f8039198e04e400486590e420824101871b19c200ec004803d0c9200e401f800d0a3e149465e812b22420e8400881390006080c106820f229e06ec0288735159e014c3cb8a3b00b23282029c00902da00f201fc039007e0502028c233029e038201fc03d0742136428f8525197a002401c801102861c0c49080f1080a23bc0ad403d80720e84008813902860024292851f0ec232f4663803d007e1bec275821d004224a420a403f827200441d0851f0072331c01e8525197a1d840a180090a3600841a6403d8a3e002432c87210412080c38d93250592338401dcaef16990046292851f197a1d8400881430012148428f83fd07fe0fec01d803d20ba4924636403d8ec204e400486590e4a080c106871b0a3e3174924909109be13840d988ef065e337ca318ace8077050c1ff83fd001200ec82e84df09c204e4004865904061c6c28f81b311de337c33a8ace8077050c1fd83fd007a1d8409c80090cb2080c38d851f074203741f3803b02a212d42b3872d0d22337c33a8acf00f2046a01dc03b0a3e003401c87610286021c1c88009043608540bb853702c208643d18ca0807b002424b80090e1a050c00485bf0ada155c2f2403b8012050c21683ff093213744778ae48073125c0044033a6ce192c01c40118012050c00880328073))) (q (q (ReplayFast.packedGroup 6 0x21b402e85c1006d00ce0128ad5000e2b4401d8a85159e4984019803d00ba0d8455781b9058a41ec54d4037858a00da01ec22b09f6173c068871f162500ee019836b00ba2b3c012811d15a900ce567800700662b4201cc02520f649541b081b8806f0d845574035803a3ad2019c425157900960038033001a0092019c36d01d500962e0802a800f001c1b7805d000226e41b68a85014a03040068a89004a39ec0cb8e770a862b4c3528e6d04de019c55e40258002001c1b7836d018201744dc8a85014a00345448e6f0e1e4cfc73a806b1cb211dc5654007959e2b54019823706c22abc01b84ed09ee1a3c5658035000e0ba40128aa6800f000411b836b06c224ac01c81bb000e125c11b935b03f500e69b281e8806f1b4400089b9046247fc01ac65f24aa2b4a019c001137208c456a805d247612e442288470fb643140198a8506be2abc2059269060a20e2019c4b9108e43143a18001137200340528a29040e03fc55e4031801a0f8400fc01f001500ae21f800a805312742538086804b0ce42f340218fb215342508112803b0084159801c804300749a58604803b09bc05c401b8c0243ca00cc897015e1664417400f801a002e005801d003611f401a80310056007400d847d001600c47c780351ed2003c1338303009a3d7a007c01d003611f400580311f1e00847ba800f1c3600d47b48f8b07a61a942cf400b803a11fc00e801b08fa3b24007800b1ed2016c23084a51efe127c70d8187005200643ae8769004a1d6413390a51e25002e764801d001e09c417a8f8b1f1e00847ba847b0015006e00e847f00363b240078e1b1eea27540058f8b032e099c1388f131ed2016c0c3803880373e2400d8032806b01041464031825600c2019c01d090604ac9508f75006a11d4019401ba0ae3dd400e84831f1200ec7c78475003500ce7c780318c920142015c0a70039008623f801d801e386c015801d1f1e125c76480211ed2061c233849300163e2c7ba8267032e00f402d40218056119c007801d1f1e124c00582711f15007632c802b08ce003c067800b1f1602dc764801b801e002c7c582711ed215ac7ba8e1b0606099c7af81971e260074010801a805700c47c78f87001e386c0158ec9008200cc7ba846f00163e2c13880371ebe2ab41338181032e00f67898039803a49c201bc271006d00ce01590611d9100ae01880b700623e3c7c38473005500c67c38031007a00cc0618ec88067126c007803904ee15d414c803300823dd42348f8900a600fc02f8a5906f2440407181eb11a100fe7c58f75001e386c1e983d90d42167a01ec0311f0e43bc764846d017900c60188ec9093600d401cc6bf268619ea01ac00f00163e2a018cf87001e386c014812100561afc88192970c963d7c1808f6926b61b04018807e8057003c7c592a10015006604f8e1a801f09bc7b4800f1d92016c00780591d91003e0d0801904e63e2c0158f8f006a1254007403583420064139802b1f1e3e2c950800f84de3da400783031ebd00ae0008497267e15d40ad829906de45b441090ed149e207c35d84ca8033068401a80810342006401a803e803b15ac139875d003a15ac2c3806d010a1b1405b8ec90082466c0949201208e0a740e083490442153c062860b1f060fbc43980b28037012c7c582711ed200ac00d8f8f20863d7c18980390f5a1dbc0378181092e025a01cd2270af202a200dc04b1f1609c47b4802b0ac6006c96d87e90fe6414c3b8806f0662012c1278c550ffe314a010cf131eea386c0158311003a006c3f4905303aa489c7bf8579051500763ae81731015002e70d8f750b2a1f9c3f48f4b00723b24020800b1ebe04a401e8f69152e3c4c00e8f8f267e15d4325904326ce0a7406b831f06d20974010834902e23cc404185af050500763f387eb0eb61fbc42b83d5003900f60208f750fce1fcc3b883d50056098c78980d500960c44037920103020d848e5400b80723b2470d800b1ed200f47648f750fce4cdc7c6864100821fbc42b87e91046068c146878f1f0e3e249438667093e009e35084c4801700e47648e1b1eea1f9c54b82430fd23d2c1ea802b070235d41818f8f267e4cdc049935b053a3e347988e73001613cc1b9819d2516028407780e903ea0bb40d687570f7a01240134039827200e47af808906023da201cc1391eea386c3f387f30ee201147b48a97115e3c4c7bf888b060e3e3c3258039012212dc0aa40459eea01141ea80d91f1d01162ba8351008902267648f751c361f9c3f488230b2a1f1c135808881b31f9c3f987710fd2208c829832f00560e04173826301b23c4c7c3823f01aa012c9b48121082222cc431875700de032411681b081b342b4131831126123c4a044cf751f1e02242478045a6b600c402240899f1e0bd47c3855d25de18f4224849f05ea3e1c06c818101124d6c01840d98d86130a053c35d1ebe3e3c01bc3031ed1007602086a50a760c0c00e8f5f288e3e22007c0a71d9204a400784672771003e7ba80a71d9204a401b8f69034243f428c878b1f0e3e2431f801d208221ec3f8840d1ce60bac00783c281ab0cb43f3404581aa04e413f8f891f1e39cc016832f008a3dd41828563081a1fa482980d90b9a098c13782711e260d0470d8f8b0f8e2b7c9388a2f26124da4351818304f64ed206ccf8f1f1239cc7ba840d0fda) (ReplayFast.packedGroup 5 0x518200fc49d0552466a00cc00300ee01ec084811104e601e4000812f09420264150801909520b3426282ff0da607bc3d0892d00e212cc298401988fa00ea001c265021201ec57982cf00ee037c93090f30c9200dc32388bb0aea4d8c14e826f07d62c04193867b08ce10cc00f9283021a09cc03c800101ce131424f914301163ad439e804102f6020c0018027105e02bc53980190052011401683371e85011678f8ae71cc900b603c80e705ae0af40d58fc08053404c7a882d71e4d009e2ba9363053a09bc93080df07d62c0419380370cf6119c00f9283021a09cc03c80291fe6403c8168f591e4a0f1c013402980f2000407380291d5a00b4746402995ce3d3478e82e11fe1000e2ba9363053a09bc93080df07d62c0419380370cf6119c00f92830cb20434030802900063e42014c10d006e037c941801f01ce01dc93084330aea4d8c14e90f30c9201ec32388bb011601041f5867b08ce09cc00080af0032042c7bc89af0051000e7b58ecb1cea3ddc78a80031e65010612383bf001a0fbc27a8529022a3e4201bc0df24c2439a014c0ab015a1dcc2b088230335007e00f800101be171a00fc00101be14ca009c03706de01249ba92d3008215c45449335049617b408f852d008a004c2df801f0c5a012c39d914f0052118c0db800a80970d14020826f00922a2401b804b06de00042b893750a5a007c20b862d11ae092c0cb804d001a49e42f685bf067e0ce40f280e504d101361f0801e809701340208001086e012a026c343068a44640718049006e08dc1b0845d04460e542d0404b81460102024c36b006d011691484f925e500e612d91f0806f0ad401c801f06722a2402086250c5a0d1403283430ae24cd4969937507c217b4444869f111200dc0da84a7032a145a00fc041068a1d540a680ed0bfa007a020c2b5013500e61a28343007206bc2634039803a00e2012c153120d002e64e800b199200346638425011e00aa005d279198e1d540008a37000e08b40348197001a109c07d800b004a212c07a85ef020203f402080c90386307a020c001020a034a012c001146e109c52480251996150c666403f84f2465a01ac72f006900b63098fd6800716d42b08381005a08fc43c84f3033a491c3f487f30fda07347a5877b10ca4a2c96085d705860b043948003062a15fc2118c70804f013c2be9339057a414c3fd8859093e009c946403d8572139201dc07900e612a42604039887e0bdc0074017882e005a01bc54f052100ce0678004804b1d0c932400780762a14567802515aa001c5688033137221b402e8037153608dc01c403780762a14567802515aa001c56880331372)) (q (ReplayFast.packedGroup 4 0x1c00580151d6a1cb411e81130dda498403c824504b1002e00f8015000609dc12680cb047a001c37693cd0a564984067807914b2006400687a300160cdc83881848033003475a873d019608f40018113018e42ac00f80cf082e01e400087a315862a6414b861e802b0dec00d823d0006001c37693cd0a5642ac9308001002a006200dc37b047a000c00386ed279a14ac855926100020db400cc01b0119001e00e80070162041c0f080b524c205ba003c01900f2001a00cc00300420034065801f0032033c00080cd1d9e0acc322402180f20d6200fc56b047a000c87b84e48033004c0018001047a032c01e85ea800f001c09e805c80074984001400b80f200045df8cb5158a32a465882af1971000e06f8265003a0064084800b059e0034008829d0006043420b827300f2000407380cf003e3f5c0d5836b06be17d4172800706aa01d433082dc803f3db47368f711e5a3d942ad86df005e119c31d92c0803309bc2e18130801701dc03d8109022201e4005809d14e2008c8f5817724c21312005c0df000601dc03d810d0212044400c801f05c606fc04c85170042033c0db849d0015007e000801f006a1e8200fc07300320f8406f8003022201e40678379072a12b42a085490b2200e4031801f004e025413e93190085009e17f86cd0552) (q (ReplayFast.packedGroup 3 0x15c05c8005800e0042000c0310bfa065c20781970002105c01f4001a4f2001400085db0bbe17f40124001800a003c31680130bfa000400481ff0829002615a8046800b0f840074001856a004c0008a590066000400288d2800300241328009032e01540008013001618b41a580ba801717f40a640098026065c13b82b50ae2222c25580050bda1d5444440058026177c067800b0bfa0024002805f273a01f2004c00b0bfa177c0098055032e06bc03e8009273a02fc25f400b819e178c3a6801314b2001402a869a800f08f400382b3002d001e0078003802a08f400180070dda4f34295801f0016296413b400b8006) (ReplayFast.packedGroup 0 0x1a000400182f70055000e0028003047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29650 : (runProg 6 (evenMask 217) (s29650,get4 s29650 0) p29650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h94 h96 h100 h102 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,Z7776,(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4806,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2009,Z5438,Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6769,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3859,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,Z4940,Z1046,Z1046⟩,⟨(R u108 Z2165 108),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3017 u90 90),Z6968,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z378,(R Z4173 u112 112),Z378,Z378⟩,⟨(R u26 Z1291 26),Z5085,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2370 u38 38),Z5851,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3213 94),Z7157,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z565,Z4640,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5320,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6399 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7536 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,Z7829,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4844,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2039,(R (R Z5476 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2884,Z6815,Z2884,Z2884⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨Z1080,Z4964,Z1080,Z1080⟩,⟨(R Z2212 u44 44),(R (R (R (R Z5757 u38 38) u100 100) u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4308,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5119,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7361,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4712 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1762 u100 100),Z5351,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2678,Z6567,Z2678,Z2678⟩,⟨Z3460,Z7604,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3746,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4875 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z5505 u112 112),Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6854,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4032,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1141,(R (R Z5017 u100 100) u112 112),Z1141,Z1141⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z5794 u38 38) u102 102),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3112,Z7079,Z3112,Z3112⟩⟩,⟨⟨(R u26 Z473 26),Z4444,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u84 Z1429 84),(R (R Z5153 u100 100) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),Z6075,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7430,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4749,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),(R Z5381 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),Z6659,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,Z7657,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R Z969 u81 81),Z4903,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2133,(R (R Z5623 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u26 Z2980 26),Z6898,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4108 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5050,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2339,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7115,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z511 u90 90),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5175,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R Z7499 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z705 94),Z4786,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1894 u38 38),Z5402,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2792,Z6727,Z2792,Z2792⟩,⟨Z3595,Z7740,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z7781,(R u1 Z7 1)⟩,⟨(R u15 Z734 15),Z4812,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2016,Z5442,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6781,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1053,Z4946,Z1053,Z1053⟩,⟨Z2171,(R Z5683 u112 112),Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z386,Z4188,Z386,Z386⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),(R Z5092 u100 100),(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨(R Z2374 u38 38),(R Z5859 u112 112),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u94 Z3219 94),Z7170,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z586,(R Z4660 u112 112),Z586,Z586⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5325,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6447,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7548 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,Z7839,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2049,(R (R Z5480 u38 38) u102 102),Z2049,Z2049⟩,⟨Z2896,Z6820,Z2896,Z2896⟩⟩,⟨⟨(R Z270 u38 38),Z3980,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z4987 u112 112),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u108 Z2219 108),(R Z5766 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3093,Z7020,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4341,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u95 95),(R Z5123 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6003,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7396,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z612,Z4728,Z612,Z612⟩,⟨Z1772,Z5357,Z1772,Z1772⟩,⟨(R u84 Z2688 84),Z6591,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3498,Z7617,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4888,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2107,(R (R Z5589 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6866,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,(R (R Z5021 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2295,(R (R Z5799 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u108 Z3117 108),(R Z7088 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z486,Z4460,Z486,Z486⟩,⟨Z1447,(R (R Z5159 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7444,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,Z4755,Z671,Z671⟩,⟨Z1822,(R (R Z5385 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6691,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,Z7669,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,⟨(R u84 Z1004 84),Z4909,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2141,Z5635,Z2141,Z2141⟩,⟨Z2992,Z6934,Z2992,Z2992⟩⟩,⟨⟨Z354,Z4116,Z354,Z354⟩,⟨(R u26 Z1236 26),Z5054,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2345,(R Z5819 u112 112),Z2345,Z2345⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),(R Z4580 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1536 94),(R Z5183 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2570 113),Z6311,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R Z7505 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z709 94),Z4791,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1912,Z5410,Z1912,Z1912⟩,⟨(R Z2802 u102 102),Z6732,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3632,Z7752,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7793,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4833,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2027,Z5451,Z2027,Z2027⟩,⟨Z2871,Z6791,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,Z4950,Z1064,Z1064⟩,⟨(R u108 Z2175 108),(R Z5702 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3050 127),Z6980,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z397,(R (R Z4280 u38 38) u102 102),Z397,Z397⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨Z2393,(R Z5865 u112 112),Z2393,Z2393⟩,⟨(R u94 Z3223 94),(R Z7311 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4680 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1712,(R (R Z5343 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6487,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7562 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,Z7852,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z4866 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),Z5487,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2906,Z6839,Z2906,Z2906⟩⟩,⟨⟨Z275,Z3992,Z275,Z275⟩,⟨(R u94 Z1111 94),Z4994,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2229,(R (R Z5784 u100 100) u112 112),Z2229,Z2229⟩,⟨(R Z3097 u44 44),Z7034,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2477 u44 44),Z6023,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7404 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4736,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1787,Z5361,Z1787,Z1787⟩,⟨(R u49 Z2705 49),Z6607,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,Z7632,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z939 u20 20),Z4895,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2112,(R Z5609 u100 100),Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z6881,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4072,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5026 u38 38) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2315,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R Z7094 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z498,(R (R Z4480 u38 38) u102 102),Z498,Z498⟩,⟨(R Z1471 u30 30),(R (R Z5163 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),Z7451,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4760,Z693,Z693⟩,⟨Z1830,(R (R Z5389 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2775,Z6713,Z2775,Z2775⟩,⟨Z3574,Z7677,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4915,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2145,(R Z5648 u112 112),Z2145,Z2145⟩,⟨Z3003,(R Z6950 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z365,Z4128,Z365,Z365⟩,⟨Z1273,Z5075,Z1273,Z1273⟩,⟨Z2351,(R Z5833 u112 112),Z2351,Z2351⟩,⟨(R Z3199 u30 30),Z7138,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4604 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5188 u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6367 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3359,(R Z7511 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z713 94),(R Z4795 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1978,(R Z5414 u112 112),Z1978,Z1978⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3639,Z7763,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7817,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4837,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2035,(R (R Z5469 u100 100) u112 112),Z2035,Z2035⟩,⟨Z2877,(R Z6797 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),(R Z4956 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2181,Z5706,Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4297 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1363,Z5101,Z1363,Z1363⟩,⟨(R Z2399 u102 102),(R Z5871 u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3234 63),Z7333,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4696 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1737 u38 38),Z5347,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2664,Z6547,Z2664,Z2664⟩,⟨Z3452,Z7576,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z789 79),(R (R Z4871 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5499 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6846,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z287,(R (R Z4016 u38 38) u102 102),Z287,Z287⟩,⟨(R u94 Z1122 94),Z5000,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2272 108),(R Z5788 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3106,Z7067,Z3106,Z3106⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5137,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u49 Z2514 49),(R Z6047 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7420,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4742 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z5377 u100 100),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6627,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3530,Z7649,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z949 84),(R Z4899 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2121,(R Z5616 u100 100),Z2121,Z2121⟩,⟨Z2965,(R Z6887 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4092,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1186,Z5033,Z1186,Z1186⟩,⟨Z2328,(R (R Z5809 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3152 127),Z7106,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z507,Z4496,Z507,Z507⟩,⟨(R u94 Z1481 94),(R Z5168 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),Z6147,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7484,Z3318,Z3318⟩⟩,⟨⟨(R Z697 u30 30),Z4765,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1843 u44 44),Z5397,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2779 u38 38),Z6718,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3579,Z7687,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z178,Z3847,Z178,Z178⟩,⟨Z1023,Z4919,Z1023,Z1023⟩,⟨Z2155,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2155,Z2155⟩,⟨(R Z3013 u90 90),(R Z6957 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z372,(R (R Z4156 u38 38) u102 102),Z372,Z372⟩,⟨(R (R Z1283 u81 81) u90 90),Z5080,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2361,(R Z5843 u112 112),Z2361,Z2361⟩,⟨Z3208,Z7152,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4620 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5192,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2594,(R Z6379 u88 88),Z2594,Z2594⟩,⟨Z3378,(R Z7528 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z717 94),Z4800,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2002,(R Z5433 u100 100),Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z6745,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,Z7767,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7778,(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4808,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2010,(R Z5439 u112 112),Z2010,Z2010⟩,⟨(R u127 Z2847 127),Z6777,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1048,(R Z4942 u100 100),Z1048,Z1048⟩,⟨(R u108 Z2166 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3018,Z6969,Z3018,Z3018⟩⟩,⟨⟨Z379,(R Z4175 u112 112),Z379,Z379⟩,⟨(R u26 Z1292 26),Z5086,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2371,(R Z5853 u112 112),Z2371,Z2371⟩,⟨Z3215,Z7159,Z3215,Z3215⟩⟩,⟨⟨Z567,Z4644,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5321,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6403,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7539 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3697,Z7830,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4845 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2040,(R (R (R Z5477 u38 38) u102 102) u112 112),Z2040,Z2040⟩,⟨Z2886,Z6816,Z2886,Z2886⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨Z1086,Z4965,Z1086,Z1086⟩,⟨(R Z2214 u44 44),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3082,Z7007,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4320,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5120,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7368,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4716 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1765,(R Z5353 u100 100),Z1765,Z1765⟩,⟨(R u84 Z2680 84),Z6571,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3463,Z7608,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4879 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5506,Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4036 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1142,(R Z5018 u100 100),Z1142,Z1142⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z5795 u38 38) u102 102),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u108 Z3113 108),Z7081,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4448,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5154 u100 100),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u113 Z2526 113),Z6079,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z7431,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4750,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R (R Z5382 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,Z7658,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3811,Z146,Z146⟩,⟨(R u84 (R u82 Z998 82) 84),Z4905,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2134,(R (R Z5624 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u26 Z2981 26),Z6900,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4109,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1205 u20 20),(R Z5051 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2342,(R (R Z5814 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7116,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4560 u100 100),Z512,Z512⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5178,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2549 49),Z6255,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7500 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z706,Z4787,Z706,Z706⟩,⟨(R Z1896 u38 38),(R Z5404 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2794,Z6728,Z2794,Z2794⟩,⟨Z3596,Z7747,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7783,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4828 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2019,(R Z5444 u100 100),Z2019,Z2019⟩,⟨Z2855,Z6783,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1057,Z4947,Z1057,Z1057⟩,⟨Z2172,Z5690,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6975,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,Z4256,Z390,Z390⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R Z5093 u38 38) u102 102),(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨Z2380,Z5860,Z2380,Z2380⟩,⟨Z3220,Z7171,Z3220,Z3220⟩⟩,⟨⟨(R Z587 u44 44),Z4664,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5326,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6455,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,(R Z7549 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7840,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,Z5481,Z2050,Z2050⟩,⟨Z2897,Z6822,Z2897,Z2897⟩⟩,⟨⟨(R Z271 u38 38),Z3985,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1108 82),Z4988,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u108 Z2223 108),(R (R Z5775 u100 100) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z7021,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4343,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u95 95),Z5124,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7397,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨Z1782,Z5358,Z1782,Z1782⟩,⟨(R u84 Z2691 84),Z6595,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3501,Z7629,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4890 u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2108,(R Z5594 u112 112),Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6867,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4052,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,(R (R Z5022 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2300,(R (R Z5800 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3119,(R Z7091 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z489,Z4464,Z489,Z489⟩,⟨(R Z1468 u30 30),(R (R Z5160 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2531 113),Z6099,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7445,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z680,Z4756,Z680,Z680⟩,⟨Z1824,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1824,Z1824⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,Z7670,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1005 84),(R Z4911 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2142,(R Z5639 u112 112),Z2142,Z2142⟩,⟨Z2994,Z6943,Z2994,Z2994⟩⟩,⟨⟨Z356,Z4117,Z356,Z356⟩,⟨(R u26 Z1238 26),Z5055,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2347,(R Z5824 u112 112),Z2347,Z2347⟩,⟨Z3177,Z7133,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4592 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5184,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6323,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z710,Z4792,Z710,Z710⟩,⟨(R Z1920 u102 102),Z5411,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2803 u102 102),Z6733,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3633,Z7753,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7794,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4834 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2028,Z5452,Z2028,Z2028⟩,⟨Z2872,(R Z6793 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u81 81),Z4951,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2176 108),(R Z5703 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3051 127),Z6981,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4284,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z5098 u112 112),Z1343,Z1343⟩,⟨(R (R Z2395 u102 102) u112 112),Z5867,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3224,(R Z7313 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z591 u44 44),Z4684,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1734 u38 38),Z5344,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,Z6535,Z2645,Z2645⟩,⟨Z3439,(R Z7563 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4867 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2066,(R Z5490 u112 112),Z2066,Z2066⟩,⟨(R Z2907 u88 88),Z6841,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z276,Z4000,Z276,Z276⟩,⟨(R u94 (R u82 Z1119 82) 94),Z4997,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z2230,(R (R Z5785 u100 100) u112 112),Z2230,Z2230⟩,⟨(R u108 Z3100 108),Z7035,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),Z5130,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2478,Z6027,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z7407 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4738,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨(R u49 Z2706 49),Z6615,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,Z7643,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),Z4896,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2113,(R (R Z5613 u100 100) u112 112),Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6882,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4076,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5027 u38 38) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2318,(R (R Z5806 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z500,Z4484,Z500,Z500⟩,⟨(R u94 Z1478 94),(R (R Z5164 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7452,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4761,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1831,(R Z5393 u112 112),Z1831,Z1831⟩,⟨(R Z2776 u38 38),Z6715,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3575,Z7683,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3830,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4916,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2146,(R Z5649 u112 112),Z2146,Z2146⟩,⟨Z3005,(R Z6952 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,⟨Z1274,Z5076,Z1274,Z1274⟩,⟨Z2352,(R Z5834 u112 112),Z2352,Z2352⟩,⟨(R Z3200 u30 30),Z7144,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5189 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6371 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7522 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z714 94),Z4796,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1989,Z5415,Z1989,Z1989⟩,⟨(R u63 Z2814 63),Z6739,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,Z7764,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7819,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4839 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2036,(R Z5470 u100 100),Z2036,Z2036⟩,⟨Z2878,(R Z6799 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),(R (R Z4957 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4299 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1364,Z5115,Z1364,Z1364⟩,⟨(R (R Z2400 u102 102) u112 112),Z5872,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),Z7341,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4700,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5348 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2669 u20 20),Z6555,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,Z7577,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5502,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2911 u88 88),Z6847,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z294,Z4020,Z294,Z294⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨(R u108 Z2278 108),(R (R Z5791 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3109 108),(R Z7068 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4432 u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u96 Z1426 96),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7422,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4744,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R (R Z5378 u100 100) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),Z6631,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,Z7650,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z950 84),(R Z4900 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2122,(R (R Z5620 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u26 Z2969 26),Z6889,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4096,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,Z5035,Z1192,Z1192⟩,⟨Z2329,(R (R Z5810 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z7108,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4500 u112 112),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u94 Z1482 94),Z5169,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7486,Z3320,Z3320⟩⟩,⟨⟨Z702,Z4766,Z702,Z702⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨Z2781,Z6719,Z2781,Z2781⟩,⟨Z3589,Z7734,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3848,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1025,Z4920,Z1025,Z1025⟩,⟨Z2156,(R (R Z5668 u100 100) u112 112),Z2156,Z2156⟩,⟨(R Z3014 u90 90),(R Z6958 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z375,Z4164,Z375,Z375⟩,⟨(R (R Z1285 u81 81) u90 90),Z5081,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,(R Z5848 u112 112),Z2364,Z2364⟩,⟨Z3209,Z7154,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5314,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2597 49),(R Z6387 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7529 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z719,Z4801,Z719,Z719⟩,⟨Z2004,(R (R Z5434 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u127 Z2837 127),Z6746,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,Z7768,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7779,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R Z4809 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2013,Z5440,Z2013,Z2013⟩,⟨(R u127 Z2849 127),(R Z6779 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1051,(R (R Z4943 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2168,(R (R Z5678 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u63 Z3019 63),Z6970,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z380,(R Z4176 u112 112),Z380,Z380⟩,⟨(R u26 Z1298 26),Z5087,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2372 u38 38),(R Z5857 u112 112),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3217,Z7162,Z3217,Z3217⟩⟩,⟨⟨Z576,Z4648,Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5323 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6411,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z7542 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3699,Z7831,Z35⟩,⟨Z758,Z4846,Z758,Z758⟩,⟨Z2047,(R (R Z5478 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2888,Z6817,Z2888,Z2888⟩⟩,⟨⟨Z261,Z3922,Z261,Z261⟩,⟨Z1092,Z4979,Z1092,Z1092⟩,⟨(R u108 Z2217 108),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3086,Z7008,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u95 95),Z5121,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5995,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7393,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4720 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1770,(R (R Z5354 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u84 Z2682 84),Z6579,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,Z7611,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3758,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4881,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z2104,Z5507,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4040,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1153,(R Z5019 u100 100),Z1153,Z1153⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R Z5797 u38 38) u102 102),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u108 Z3114 108),(R Z7082 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u26 Z478 26),Z4452,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5157 u38 38) u102 102),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u113 Z2527 113),Z6087,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7432,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4752,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1819,(R (R Z5383 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3550,Z7664,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨(R u84 (R u82 Z999 82) 84),Z4906,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2135,(R Z5628 u112 112),Z2135,Z2135⟩,⟨(R u26 Z2984 26),Z6929,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z349,Z4111,Z349,Z349⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5052 u112 112),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2343,(R (R Z5815 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4572 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1534 94),(R Z5179 u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2568 113),Z6279,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z7502 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z707 94),(R Z4789 u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1897,Z5406,Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z6729,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3613,Z7750,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7786,(R u1 Z18 1)⟩,⟨(R u15 Z737 15),(R (R Z4829 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2024,(R (R Z5445 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1058,(R Z4948 u112 112),Z1058,Z1058⟩,⟨(R u108 Z2173 108),(R Z5694 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z392,Z4264,Z392,Z392⟩,⟨(R (R u26 Z1311 26) u30 30),Z5094,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2381,(R Z5863 u112 112),Z2381,Z2381⟩,⟨(R u94 Z3221 94),Z7172,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4668,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5340,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6479,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R Z7550 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7849,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R (R Z4864 u100 100) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2051 u38 38),Z5483,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2899,Z6826,Z2899,Z2899⟩⟩,⟨⟨(R Z272 u38 38),Z3987,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1109 82),Z4990,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u108 Z2224 108),(R (R Z5779 u100 100) u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),Z7031,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),Z5126,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2475 u44 44),Z6015,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7399 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R Z5359 u112 112),Z1783,Z1783⟩,⟨(R Z2694 u100 100),Z6599,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z917,Z4892,Z917,Z917⟩,⟨Z2109,Z5595,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4060,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1171,(R (R Z5024 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2305,(R (R Z5801 u38 38) u102 102),Z2305,Z2305⟩,⟨Z3124,(R Z7092 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4468,Z492,Z492⟩,⟨(R Z1469 u30 30),(R (R (R Z5161 u38 38) u102 102) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2532 113),(R Z6115 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7449,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,(R Z4758 u100 100),Z689,Z689⟩,⟨Z1825,(R (R Z5387 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2753,Z6703,Z2753,Z2753⟩,⟨Z3569,Z7671,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1006 84),(R (R Z4912 u38 38) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2143,(R Z5643 u112 112),Z2143,Z2143⟩,⟨Z2997,(R Z6947 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,⟨(R u26 Z1241 26),Z5056,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2348,(R Z5828 u112 112),Z2348,Z2348⟩,⟨Z3185,Z7135,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4596 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5186,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2572 113),Z6343,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,(R Z7509 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z711 94),Z4793,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1922 u102 102),(R Z5412 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2804 u102 102),(R Z6734 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3635,Z7755,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7795,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,Z5453,Z2029,Z2029⟩,⟨Z2874,(R Z6794 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u81 81),Z4953,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2177 108),(R Z5704 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3056 127),Z6992,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z401,Z4288,Z401,Z401⟩,⟨Z1350,Z5099,Z1350,Z1350⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5869 u112 112),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7316 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z593,Z4688,Z593,Z593⟩,⟨(R Z1735 u38 38),Z5345,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3445,(R Z7564 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R (R Z4868 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5491,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2908 u88 88),Z6842,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z4998 u112 112),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z2241,(R Z5786 u100 100),Z2241,Z2241⟩,⟨Z3101,Z7036,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5134 u112 112),Z1404,Z1404⟩,⟨(R Z2479 u44 44),Z6031,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7408 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z643,Z4739,Z643,Z643⟩,⟨Z1789,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1789,Z1789⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z7645,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z941 u20 20),Z4897,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2115,(R Z5614 u100 100),Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6883,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4084 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5028 u38 38) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2326,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2326,Z2326⟩,⟨Z3149,Z7098,Z3149,Z3149⟩⟩,⟨⟨Z503,Z4488,Z503,Z503⟩,⟨(R u94 Z1479 94),Z5165,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6139,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7458,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4763,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1834,Z5395,Z1834,Z1834⟩,⟨(R Z2777 u38 38),Z6716,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3577,Z7685,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,⟨(R u84 Z1016 84),(R Z4917 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2153,Z5650,Z2153,Z2153⟩,⟨Z3008,(R Z6955 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z369,Z4140,Z369,Z369⟩,⟨Z1280,(R Z5078 u100 100),Z1280,Z1280⟩,⟨Z2358,Z5835,Z2358,Z2358⟩,⟨(R Z3201 u30 30),Z7149,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4612 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6373 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3373,(R Z7524 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z715,Z4797,Z715,Z715⟩,⟨Z1990,Z5416,Z1990,Z1990⟩,⟨(R u63 Z2815 63),Z6740,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,Z7765,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7820,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R (R Z4840 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2037,(R Z5471 u100 100),Z2037,Z2037⟩,⟨Z2880,(R Z6803 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R Z4962 u112 112),Z1076,Z1076⟩,⟨Z2187,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2187,Z2187⟩,⟨(R u127 Z3063 127),Z7000,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4300 u112 112),Z406,Z406⟩,⟨Z1366,(R Z5117 u100 100),Z1366,Z1366⟩,⟨Z2401,Z5955,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7358,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,Z4704,Z602,Z602⟩,⟨(R (R Z1760 u100 100) u102 102),Z5349,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2670 u20 20),Z6559,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3456,Z7596,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3743,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4873 u38 38) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5503 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2912,Z6849,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4024,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1130,(R (R (R Z5012 u38 38) u100 100) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2284 108),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3110,Z7069,Z3110,Z3110⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4436 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u96 Z1427 96),(R Z5149 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z7424,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4747 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z5379 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),Z6639,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z7651,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z951 84),Z4901,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2125,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2125,Z2125⟩,⟨Z2977,Z6891,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4100,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1198,Z5044,Z1198,Z1198⟩,⟨Z2330,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4508,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1499 u95 95),Z5171,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2544 49),Z6159,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z7487,Z3321,Z3321⟩⟩,⟨⟨(R u94 Z703 94),Z4767,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1892 u38 38),(R Z5399 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2783,Z6721,Z2783,Z2783⟩,⟨Z3591,Z7738,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1037,Z4937,Z1037,Z1037⟩,⟨(R u108 Z2163 108),(R Z5669 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3015 u90 90),Z6959,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z376,Z4168,Z376,Z376⟩,⟨(R (R Z1286 u81 81) u90 90),Z5083,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2367,(R Z5849 u112 112),Z2367,Z2367⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z4632,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5317 u100 100),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2598 49),(R Z6391 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z7530 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),(R Z4803 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2006,Z5435,Z2006,Z2006⟩,⟨(R u127 Z2840 127),Z6747,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,Z7769,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7780,(R u1 Z6 1)⟩,⟨(R u15 Z732 15),Z4811,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2015,Z5441,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6780,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1052,Z4944,Z1052,Z1052⟩,⟨Z2169,(R (R Z5679 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z383,Z4184,Z383,Z383⟩,⟨(R u26 Z1304 26),Z5089,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2373 u38 38),(R Z5858 u112 112),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3218 94),Z7169,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z579,Z4652,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5324,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6423,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R Z7546 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,Z7832,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4847,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2048,(R (R Z5479 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2891,Z6819,Z2891,Z2891⟩⟩,⟨⟨Z268,Z3976,Z268,Z268⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z4982 u38 38) u102 102),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u108 Z2218 108),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3092 u44 44),Z7018,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4336 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u95 95),Z5122,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z7395,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4724,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1771,Z5356,Z1771,Z1771⟩,⟨(R u84 Z2686 84),Z6587,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3467,Z7616,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z4887,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z2105,Z5508,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6862,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨Z1154,(R Z5020 u100 100),Z1154,Z1154⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R (R Z5798 u38 38) u102 102) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3115,(R Z7085 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z481,(R Z4456 u112 112),Z481,Z481⟩,⟨(R u96 Z1439 96),(R (R Z5158 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2528 113),Z6091,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7433,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z4753,Z669,Z669⟩,⟨Z1821,(R (R Z5384 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z6671,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7665,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z156,Z3814,Z156,Z156⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4908,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨Z2986,(R Z6932 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,⟨Z1235,(R Z5053 u112 112),Z1235,Z1235⟩,⟨Z2344,(R (R Z5816 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7130,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4576 u100 100) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1535 94),Z5180,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2569 113),Z6291,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R Z7503 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z708,(R (R Z4790 u38 38) u102 102),Z708,Z708⟩,⟨Z1911,(R Z5408 u112 112),Z1911,Z1911⟩,⟨Z2801,Z6730,Z2801,Z2801⟩,⟨Z3620,Z7751,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7792,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4831,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2025,(R Z5450 u112 112),Z2025,Z2025⟩,⟨Z2870,Z6790,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),Z3869,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,Z4949,Z1063,Z1063⟩,⟨(R u108 Z2174 108),(R Z5698 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3049 127),Z6979,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z394,(R Z4276 u100 100),Z394,Z394⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),Z5095,(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨Z2384,(R Z5864 u112 112),Z2384,Z2384⟩,⟨(R u94 Z3222 94),(R Z7308 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4672,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5342 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6483,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R Z7551 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7850,(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R Z4865 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2052 u38 38),(R Z5484 u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2902,Z6827,Z2902,Z2902⟩⟩,⟨⟨(R Z273 u38 38),Z3988,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u94 Z1110 94),(R (R Z4993 u38 38) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2225 108),(R (R Z5783 u100 100) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3096 u44 44),Z7033,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5128 u100 100),Z1394,Z1394⟩,⟨(R Z2476 u44 44),Z6019,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7401 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4735,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,Z5360,Z1786,Z1786⟩,⟨Z2700,Z6603,Z2700,Z2700⟩,⟨Z3506,Z7631,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),(R Z4894 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2110,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6880,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4064,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5025 u38 38) u102 102) u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2313,(R (R Z5802 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R Z7093 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z496,(R Z4476 u100 100),Z496,Z496⟩,⟨(R Z1470 u30 30),(R (R Z5162 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),Z6123,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7450,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4759 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1828,(R (R Z5388 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2768,Z6707,Z2768,Z2768⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3828,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4913,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2144,(R Z5647 u112 112),Z2144,Z2144⟩,⟨Z3002,(R Z6949 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z364,Z4120,Z364,Z364⟩,⟨(R u26 Z1242 26),Z5073,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2349,(R Z5832 u112 112),Z2349,Z2349⟩,⟨Z3194,Z7136,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4600 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5187 u112 112),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2573 113),(R Z6363 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,(R Z7510 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z712,Z4794,Z712,Z712⟩,⟨Z1977,(R Z5413 u112 112),Z1977,Z1977⟩,⟨(R Z2805 u102 102),Z6735,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3637,Z7758,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7796,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2030,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2030,Z2030⟩,⟨Z2875,(R Z6796 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u81 81),Z4954,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2178 108),Z5705,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3057 127),Z6997,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4292,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1362,Z5100,Z1362,Z1362⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5870 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),Z7331,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4692,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1736,Z5346,Z1736,Z1736⟩,⟨Z2661,Z6543,Z2661,Z2661⟩,⟨Z3451,(R Z7566 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3733,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4869 u38 38) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5493,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2909 u88 88),Z6845,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z285,(R Z4012 u100 100),Z285,Z285⟩,⟨(R u82 Z1121 82),Z4999,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 Z2271 108),(R Z5787 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),Z7066,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨(R u26 Z1410 26),Z5135,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2510 49),Z6039,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7414,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4741 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R Z5374 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2717 49),Z6623,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,Z7646,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),(R Z4898 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2116,(R Z5615 u100 100),Z2116,Z2116⟩,⟨Z2961,Z6885,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4088 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1185,(R Z5032 u112 112),Z1185,Z1185⟩,⟨Z2327,(R (R Z5808 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z7104,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4492,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1480 94),Z5166,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z6143,Z2541,Z2541⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩,⟨⟨(R Z696 u30 30),(R Z4764 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1837,Z5396,Z1837,Z1837⟩,⟨(R Z2778 u38 38),(R Z6717 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,Z7686,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3832,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4918,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2154,Z5651,Z2154,Z2154⟩,⟨Z3012,(R Z6956 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z370,Z4144,Z370,Z370⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5079 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2360,Z5836,Z2360,Z2360⟩,⟨(R Z3203 u30 30),Z7151,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4616 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6375 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3375,(R Z7527 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z716 94),Z4798,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2001,Z5417,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7766,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3692,Z7827,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4842,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2038,(R (R Z5474 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2883,(R Z6804 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1079,Z4963,Z1079,Z1079⟩,⟨Z2189,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2189,Z2189⟩,⟨Z3068,Z7005,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),Z4304,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5118 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7359,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4708,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5350,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2671 u20 20),Z6563,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4874 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5504 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),Z6853,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4028,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1135,(R Z5016 u100 100),Z1135,Z1135⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z5793 u38 38) u102 102),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3111 108),Z7070,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z472,Z4440,Z472,Z472⟩,⟨(R u84 Z1428 84),(R Z5150 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2524 49),Z6071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7425,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4748,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z5380 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),Z6647,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3545,Z7653,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z952 84),Z4902,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2131,(R (R Z5622 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u26 Z2978 26),Z6892,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4104,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5047 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2338,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4512,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5174 u112 112),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z7494 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z704,Z4784,Z704,Z704⟩,⟨(R Z1893 u38 38),Z5401,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2790,Z6722,Z2790,Z2790⟩,⟨Z3593,Z7739,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3858,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1045,Z4939,Z1045,Z1045⟩,⟨(R u108 Z2164 108),(R (R Z5672 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3016 u90 90),Z6961,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z377,Z4172,Z377,Z377⟩,⟨(R Z1287 u81 81),(R Z5084 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2369 u38 38),Z5850,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3212 94),Z7156,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z562,(R Z4636 u112 112),Z562,Z562⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5318 u38 38) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2609 49),(R Z6395 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R Z7532 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4804 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2007,Z5436,Z2007,Z2007⟩,⟨(R u127 Z2841 127),(R Z6765 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3658,Z7775,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29650 ok29650)
